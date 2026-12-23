/-
The power map of the three-sphere and its degree.
-/
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.SingularHomology.MayerVietorisNaturality
import Canon.Lemmas.CWComplex.CellularComparison

/-!
# The power map of the three-sphere

For an integer `q`, the map `F_q (z, w) = (z, ‖w‖ (w / ‖w‖) ^ q)` of the unit sphere of `ℂ²`
(`Manifold3.ComplexSphere.powerMap`) intertwines the rotation `(a, b)` with the rotation
`(a, b ^ q)` (`Manifold3.ComplexSphere.powerMap_rot`) and has degree `q`: it multiplies the third
integral homology of the sphere by `q` (`Manifold3.ComplexSphere.homologyMap_powerMap`).

The degree is computed by two Mayer–Vietoris squares.  The map `F_q` preserves the first
coordinate, and is the identity on the circle `w = 0`, so it preserves the complement of every
subset of that circle.

* On the complement of the circle `w = 0`, which deforms onto the circle `z = 0` and is mapped to
  the unit circle by `(z, w) ↦ w / ‖w‖`, a homotopy equivalence that intertwines `F_q` with
  `u ↦ u ^ q`, the first homology is multiplied by `q`
  (`Manifold3.ComplexSphere.map_powerMap_setOf_ne`).
* The complements of the two half circles from `(1, 0)` to `(-1, 0)` are acyclic, their
  intersection is the complement of the circle and their union is the complement of the two
  points `(1, 0)`, `(-1, 0)`, whose second homology is therefore multiplied by `q`.
* The complements of the two points are acyclic and cover the sphere, whose third homology is
  therefore multiplied by `q`.

Each step uses that the connecting morphism of the Mayer–Vietoris sequence of two acyclic open
sets is a monomorphism that is natural for maps preserving the two sets
(`SingularHomology.map_union_eq_zsmul`).
-/

open Metric AlgebraicTopology CategoryTheory

namespace SingularHomology

universe v u

/-- An endomorphism that is intertwined by a monomorphism with the multiplication by an integer
is the multiplication by that integer. -/
theorem eq_zsmul_id_of_mono {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C} (δ : X ⟶ Y)
    [Mono δ] {f : X ⟶ X} {g : Y ⟶ Y} (h : δ ≫ g = f ≫ δ) {q : ℤ} (hg : g = q • 𝟙 Y) :
    f = q • 𝟙 X := by
  rw [← cancel_mono δ, ← h, hg, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id,
    Category.id_comp]

variable {S : Type} [TopologicalSpace S]

/-- The singular homology in degree `n` with integer coefficients of the spaces in `Type`, as a
functor to abelian groups. -/
noncomputable abbrev intHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- Mayer–Vietoris step: if a self-map preserving two open sets without homology in degree
`n + 1` multiplies the homology in degree `n` of their intersection by `q`, it multiplies the
homology in degree `n + 1` of their union by `q`. -/
theorem map_union_eq_zsmul (f : C(S, S)) {A B : Set S} (hA : IsOpen A) (hB : IsOpen B)
    (hfA : Set.MapsTo f A A) (hfB : Set.MapsTo f B B) (n : ℕ)
    (hA' : Limits.IsZero ((intHomology (n + 1)).obj (TopCat.of ↥A)))
    (hB' : Limits.IsZero ((intHomology (n + 1)).obj (TopCat.of ↥B))) (q : ℤ)
    (hI : Set.MapsTo f (A ∩ B) (A ∩ B)) (hU : Set.MapsTo f (A ∪ B) (A ∪ B))
    (h : (intHomology n).map (TopCat.ofHom (restrictPair f hI)) = q • 𝟙 _) :
    (intHomology (n + 1)).map (TopCat.ofHom (restrictPair f hU)) = q • 𝟙 _ := by
  have := SingularHomology.mono_unionMayerVietorisδ (ModuleCat.of ℤ (ULift.{0} ℤ)) A B hA hB n
    hA' hB'
  exact eq_zsmul_id_of_mono
    (SingularHomology.unionMayerVietorisδ (ModuleCat.of ℤ (ULift.{0} ℤ)) A B hA hB n)
    (SingularHomology.unionMayerVietorisδ_naturality (ModuleCat.of ℤ (ULift.{0} ℤ)) f hA hB hA hB
      hI hU hfA hfB n) h

/-- If a self-map multiplies the homology of a subset by `q`, it multiplies the homology of
every equal subset by `q`. -/
theorem map_restrictPair_congr (f : C(S, S)) {U V : Set S} (hUV : U = V) (n : ℕ) (q : ℤ)
    (hU : Set.MapsTo f U U) (hV : Set.MapsTo f V V)
    (h : (intHomology n).map (TopCat.ofHom (restrictPair f hU)) = q • 𝟙 _) :
    (intHomology n).map (TopCat.ofHom (restrictPair f hV)) = q • 𝟙 _ := by
  subst hUV
  exact h

/-- If a self-map multiplies by `q` the homology of a subset that is the whole space, it
multiplies the homology of the space by `q`. -/
theorem homologyMap_eq_zsmul_of_univ (f : C(S, S)) {U : Set S} (hU : U = Set.univ) (n : ℕ)
    (q : ℤ) (hfU : Set.MapsTo f U U)
    (h : (intHomology n).map (TopCat.ofHom (restrictPair f hfU)) = q • 𝟙 _)
    (c : (singularChainComplexB ℤ S).homology n) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom c = q • c := by
  obtain ⟨c', rfl⟩ := (bijective_homologyMap_subtype_val_of_eq_univ ℤ U hU n).2 c
  have h1 : (intHomology n).map (TopCat.ofHom (restrictPair f hfU)) ≫
      (intHomology n).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S))) =
      (intHomology n).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S))) ≫
        (intHomology n).map (TopCat.ofHom f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have h1' : q • (intHomology n).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S))) =
      (intHomology n).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S))) ≫
        (intHomology n).map (TopCat.ofHom f) := by
    rw [← h1, h, Preadditive.zsmul_comp, Category.id_comp]
  exact (congrArg (fun φ => φ.hom c') h1').symm

end SingularHomology

namespace Manifold3.ComplexSphere

open SingularHomology

/-- The map `w ↦ ‖w‖ (w / ‖w‖) ^ q` of the complex plane, with value `0` at `0`. -/
noncomputable def powC (q : ℤ) (w : ℂ) : ℂ := (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ q

/-- A non-zero complex number divided by its norm has norm `1`. -/
theorem norm_div_norm {w : ℂ} (hw : w ≠ 0) : ‖w / (‖w‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]

/-- The map `w ↦ ‖w‖ (w / ‖w‖) ^ q` preserves the norm. -/
theorem norm_powC (q : ℤ) (w : ℂ) : ‖powC q w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [powC]
  · rw [powC, norm_mul, norm_zpow, norm_div_norm hw, one_zpow, mul_one, Complex.norm_real,
      norm_norm]

/-- The map `w ↦ ‖w‖ (w / ‖w‖) ^ q` vanishes only at `0`. -/
theorem powC_eq_zero_iff {q : ℤ} {w : ℂ} : powC q w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_powC, norm_eq_zero]

/-- The map `w ↦ ‖w‖ (w / ‖w‖) ^ q` is continuous, also at `0`. -/
theorem continuous_powC (q : ℤ) : Continuous (powC q) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : powC q 0 = 0 := powC_eq_zero_iff.2 rfl
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_powC]
    exact tendsto_norm_zero
  · have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have h1 : ContinuousAt (fun w : ℂ => (‖w‖ : ℂ)) w :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    exact h1.mul ((continuousAt_id.div h1 hn).zpow₀ q (Or.inl (div_ne_zero hw hn)))

/-- The map `w ↦ ‖w‖ (w / ‖w‖) ^ q` turns the multiplication by a unit complex number `b`
into the multiplication by `b ^ q`. -/
theorem powC_circle_mul (q : ℤ) (b : Circle) (w : ℂ) :
    powC q (b * w) = ((b ^ q : Circle) : ℂ) * powC q w := by
  rw [powC, powC, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, mul_zpow, Circle.coe_zpow]
  ring

/-- The map `(z, w) ↦ (z, ‖w‖ (w / ‖w‖) ^ q)` of the unit sphere of `ℂ²`, for an integer `q`
(with value `(z, 0)` at `w = 0`). -/
noncomputable def powerMap (q : ℤ) :
    C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun x := mk ((x : EuclideanSpace ℂ (Fin 2)) 0) (powC q ((x : EuclideanSpace ℂ (Fin 2)) 1))
    (by rw [norm_powC]; exact norm_sq_add x)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_coord 0
    · exact (continuous_powC q).comp (continuous_coord 1)

/-- The power map preserves the first coordinate. -/
@[simp]
theorem powerMap_zero (q : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (powerMap q x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 0 :=
  rfl

/-- The second coordinate of the image of `(z, w)` under the power map is
`‖w‖ (w / ‖w‖) ^ q`. -/
@[simp]
theorem powerMap_one (q : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (powerMap q x : EuclideanSpace ℂ (Fin 2)) 1 = powC q ((x : EuclideanSpace ℂ (Fin 2)) 1) :=
  rfl

/-- The power map intertwines the rotation `(a, b)` with the rotation `(a, b ^ q)`. -/
theorem powerMap_rot (q : ℤ) (a b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    powerMap q (rot a b x) = rot a (b ^ q) (powerMap q x) := by
  apply ext
  · rw [powerMap_zero, rot_zero, rot_zero, powerMap_zero]
  · simp [powC_circle_mul]

section Degree

/-- The power map fixes the points of the circle `w = 0`. -/
theorem powerMap_eq_self (q : ℤ) {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0) :
    powerMap q x = x := by
  apply ext
  · rfl
  · rw [powerMap_one, hx]
    exact powC_eq_zero_iff.2 rfl

/-- The power map preserves the complement of every subset of the circle `w = 0`. -/
theorem mapsTo_powerMap_compl (q : ℤ) {P : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (hP : P ⊆ {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) :
    Set.MapsTo (powerMap q) Pᶜ Pᶜ := by
  intro x hx hx'
  have h1 : (powerMap q x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := hP hx'
  rw [powerMap_one, powC_eq_zero_iff] at h1
  rw [powerMap_eq_self q h1] at hx'
  exact hx hx'

/-- The point `(1, 0)`. -/
noncomputable def poleP : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := mk 1 0 (by simp)

/-- The point `(-1, 0)`. -/
noncomputable def poleM : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := mk (-1) 0 (by simp)

/-- The upper half `s ↦ (e ^ (i π s), 0)` of the circle `w = 0`, from `(1, 0)` to `(-1, 0)`. -/
noncomputable def arcP : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun s := mk (Circle.exp (Real.pi * s)) 0 (by rw [Circle.norm_coe]; simp)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val))
    · exact continuous_const

/-- The lower half `s ↦ (e ^ (-i π s), 0)` of the circle `w = 0`, from `(1, 0)` to `(-1, 0)`. -/
noncomputable def arcM : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun s := mk (Circle.exp (-(Real.pi * s))) 0 (by rw [Circle.norm_coe]; simp)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val).neg)
    · exact continuous_const

/-! ### The two arcs -/

/-- The upper half circle is an arc. -/
theorem arcP_injective : Function.Injective arcP := by
  intro s t h
  have h0 : ((Circle.exp (Real.pi * s) : Circle) : ℂ) = (Circle.exp (Real.pi * t) : Circle) :=
    congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => (x : EuclideanSpace ℂ (Fin 2)) 0) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h0)
  have hs := s.2
  have ht := t.2
  have hπ := Real.pi_pos
  have h1 : (s : ℝ) = t + m * 2 := by
    have : Real.pi * (s : ℝ) = Real.pi * (t + m * 2) := by rw [hm]; ring
    exact mul_left_cancel₀ hπ.ne' this
  have hm0 : m = 0 := by
    have h4 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < m)
    have h5 : m < 1 := by exact_mod_cast (by linarith [hs.2, ht.1] : (m : ℝ) < 1)
    omega
  rw [hm0] at h1
  exact Subtype.ext (by simpa using h1)

/-- The lower half circle is an arc. -/
theorem arcM_injective : Function.Injective arcM := by
  intro s t h
  have h0 : ((Circle.exp (-(Real.pi * s)) : Circle) : ℂ) =
      (Circle.exp (-(Real.pi * t)) : Circle) :=
    congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => (x : EuclideanSpace ℂ (Fin 2)) 0) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h0)
  have hs := s.2
  have ht := t.2
  have hπ := Real.pi_pos
  have h1 : (t : ℝ) = s + m * 2 := by
    have : Real.pi * (t : ℝ) = Real.pi * (s + m * 2) := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  have hm0 : m = 0 := by
    have h4 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hs.2, ht.1] : (-1 : ℝ) < m)
    have h5 : m < 1 := by exact_mod_cast (by linarith [hs.1, ht.2] : (m : ℝ) < 1)
    omega
  rw [hm0] at h1
  exact Subtype.ext (by simpa using h1.symm)

/-- The upper half circle starts at `(1, 0)`. -/
theorem arcP_zero : arcP 0 = poleP := by
  apply ext
  · change ((Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) : Circle) : ℂ) = 1
    simp
  · rfl

/-- The upper half circle ends at `(-1, 0)`. -/
theorem arcP_one : arcP 1 = poleM := by
  apply ext
  · change ((Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) : Circle) : ℂ) = -1
    simp [Circle.coe_exp]
  · rfl

/-- The lower half circle starts at `(1, 0)`. -/
theorem arcM_zero : arcM 0 = poleP := by
  apply ext
  · change ((Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))) : Circle) : ℂ) = 1
    simp
  · rfl

/-- The lower half circle ends at `(-1, 0)`. -/
theorem arcM_one : arcM 1 = poleM := by
  apply ext
  · change ((Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) : Circle) : ℂ) = -1
    rw [Circle.exp_neg, Circle.coe_inv, Circle.coe_exp]
    simp
  · rfl

/-- The two half circles meet in their end points. -/
theorem range_arcP_inter_range_arcM :
    Set.range arcP ∩ Set.range arcM = {poleP, poleM} := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h0 : ((Circle.exp (-(Real.pi * t)) : Circle) : ℂ) = (Circle.exp (Real.pi * s) : Circle) :=
      congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        (x : EuclideanSpace ℂ (Fin 2)) 0) ht
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h0)
    have hs := s.2
    have ht' := t.2
    have hπ := Real.pi_pos
    have h1 : -(t : ℝ) = s + m * 2 := by
      have : Real.pi * (-(t : ℝ)) = Real.pi * (s + m * 2) := by linarith
      exact mul_left_cancel₀ hπ.ne' this
    have h4 : (-2 : ℤ) < m := by exact_mod_cast (by linarith [hs.2, ht'.2] : (-2 : ℝ) < m)
    have h5 : m < 1 := by exact_mod_cast (by linarith [hs.1, ht'.1] : (m : ℝ) < 1)
    have hm' : m = -1 ∨ m = 0 := by omega
    rcases hm' with rfl | rfl
    · -- `s + t = 2`
      have hs1 : (s : ℝ) = 1 := by
        push_cast at h1
        linarith [hs.2, ht'.2]
      have : s = 1 := Subtype.ext hs1
      rw [this, arcP_one]
      exact Or.inr rfl
    · -- `s + t = 0`
      have hs0 : (s : ℝ) = 0 := by
        push_cast at h1
        linarith [hs.1, ht'.1]
      have : s = 0 := Subtype.ext hs0
      rw [this, arcP_zero]
      exact Or.inl rfl
  · rintro x (rfl | rfl)
    · exact ⟨⟨0, arcP_zero⟩, ⟨0, arcM_zero⟩⟩
    · exact ⟨⟨1, arcP_one⟩, ⟨1, arcM_one⟩⟩

/-- The two half circles cover the circle `w = 0`. -/
theorem range_arcP_union_range_arcM :
    Set.range arcP ∪ Set.range arcM =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
  apply Set.Subset.antisymm
  · rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> rfl
  · intro x hx
    have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := hx
    have h := norm_sq_add x
    rw [hx1, norm_zero] at h
    have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
      have h0 := norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0)
      nlinarith
    let u : Circle := ⟨(x : EuclideanSpace ℂ (Fin 2)) 0, mem_sphere_zero_iff_norm.2 hn⟩
    have hu := Circle.exp_arg u
    have hπ := Real.pi_pos
    have harg := Complex.arg_mem_Ioc (u : ℂ)
    rcases le_or_gt 0 (Complex.arg (u : ℂ)) with h0 | h0
    · refine Or.inl ⟨⟨Complex.arg (u : ℂ) / Real.pi, div_nonneg h0 hπ.le,
        (div_le_one hπ).2 harg.2⟩, ?_⟩
      apply ext
      · change ((Circle.exp (Real.pi * (Complex.arg (u : ℂ) / Real.pi)) : Circle) : ℂ) = (u : ℂ)
        rw [mul_div_cancel₀ _ hπ.ne', hu]
      · exact hx1.symm
    · refine Or.inr ⟨⟨-Complex.arg (u : ℂ) / Real.pi, div_nonneg (by linarith) hπ.le,
        (div_le_one hπ).2 (by linarith [harg.1])⟩, ?_⟩
      apply ext
      · change ((Circle.exp (-(Real.pi * (-Complex.arg (u : ℂ) / Real.pi))) : Circle) : ℂ) =
          (u : ℂ)
        rw [mul_div_cancel₀ _ hπ.ne', neg_neg, hu]
      · exact hx1.symm

/-! ### The first homology of the complement of the circle `w = 0` -/

/-- The direction `w / ‖w‖` of the second coordinate, on the complement of the circle `w = 0`. -/
noncomputable def dirMap :
    C(↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0},
      Circle) where
  toFun x := ⟨(x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ),
    mem_sphere_zero_iff_norm.2 (norm_div_norm x.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div ((continuous_coord 1).comp continuous_subtype_val)
      (Complex.continuous_ofReal.comp ((continuous_coord 1).comp continuous_subtype_val).norm) ?_
    intro x
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)

/-- The circle `u ↦ (0, u)` in the complement of the circle `w = 0`. -/
noncomputable def secMap :
    C(Circle,
      ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}) where
  toFun u := ⟨mk 0 u (by rw [Circle.norm_coe]; simp), Circle.coe_ne_zero u⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i
    · exact continuous_const
    · exact continuous_subtype_val

/-- For `τ` in the unit interval and a point `(z, w)` of the sphere with `w ≠ 0`, the number
`1 - τ² ‖z‖²` is positive. -/
theorem one_sub_sq_mul_norm_sq_pos (τ : unitInterval)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}) :
    0 < 1 - (τ : ℝ) ^ 2 * ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := by
  have h := norm_sq_add x.1
  have hw : 0 < ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
    have := norm_pos_iff.2 x.2
    positivity
  have hτ : (τ : ℝ) ^ 2 ≤ 1 := by
    have h0 := τ.2.1
    have h1 := τ.2.2
    nlinarith
  have hz : 0 ≤ ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := by positivity
  nlinarith

/-- The deformation `(z, w) ↦ (τ z, √(1 - τ² ‖z‖²) w / ‖w‖)` of the complement of the circle
`w = 0` onto the circle `z = 0`. -/
noncomputable def retractHomotopy :
    ContinuousMap.Homotopy (secMap.comp dirMap)
      (ContinuousMap.id
        ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}) where
  toFun p := ⟨mk (((p.1 : ℝ) : ℂ) * (p.2.1 : EuclideanSpace ℂ (Fin 2)) 0)
      ((Real.sqrt (1 - (p.1 : ℝ) ^ 2 * ‖(p.2.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℂ) *
        ((p.2.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(p.2.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)))
      (by
        have h := one_sub_sq_mul_norm_sq_pos p.1 p.2
        rw [norm_mul, norm_mul, norm_div_norm p.2.2, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
          Real.sq_sqrt h.le]
        ring),
    by
      have h := one_sub_sq_mul_norm_sq_pos p.1 p.2
      have hn : (‖(p.2.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2.2)
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 h))
        (div_ne_zero p.2.2 hn)⟩
  continuous_toFun := by
    have c0 : Continuous fun p : unitInterval ×
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =>
        (p.2.1 : EuclideanSpace ℂ (Fin 2)) 0 :=
      (continuous_coord 0).comp (continuous_subtype_val.comp continuous_snd)
    have c1 : Continuous fun p : unitInterval ×
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =>
        (p.2.1 : EuclideanSpace ℂ (Fin 2)) 1 :=
      (continuous_coord 1).comp (continuous_subtype_val.comp continuous_snd)
    have cτ : Continuous fun p : unitInterval ×
        {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =>
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    fin_cases i
    · exact (Complex.continuous_ofReal.comp cτ).mul c0
    · refine (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub ((cτ.pow 2).mul (c0.norm.pow 2))))).mul
        (c1.div (Complex.continuous_ofReal.comp c1.norm) ?_)
      intro p
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2.2)
  map_zero_left x := by
    apply Subtype.ext
    apply ext
    · change (((0 : unitInterval) : ℝ) : ℂ) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 = 0
      simp
    · change (Real.sqrt (1 - ((0 : unitInterval) : ℝ) ^ 2 *
          ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℂ) *
          ((x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)) =
        (x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)
      simp
  map_one_left x := by
    apply Subtype.ext
    apply ext
    · change (((1 : unitInterval) : ℝ) : ℂ) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 =
        (x.1 : EuclideanSpace ℂ (Fin 2)) 0
      simp
    · change (Real.sqrt (1 - ((1 : unitInterval) : ℝ) ^ 2 *
          ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℂ) *
          ((x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)) =
        (x.1 : EuclideanSpace ℂ (Fin 2)) 1
      have h := norm_sq_add x.1
      have hn : (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
      have hs : 1 - ((1 : unitInterval) : ℝ) ^ 2 * ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 =
          ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
        have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        rw [h1]
        linarith
      rw [hs, Real.sqrt_sq (norm_nonneg _)]
      field_simp

/-- On the complement of the circle `w = 0`, which is homotopy equivalent to the circle by
`(z, w) ↦ w / ‖w‖`, the power map multiplies the first homology by `q`. -/
theorem map_powerMap_setOf_ne (q : ℤ)
    (hW : Set.MapsTo (powerMap q)
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}) :
    (intHomology 1).map (TopCat.ofHom (restrictPair (powerMap q) hW)) = q • 𝟙 _ := by
  -- the direction map is injective on homology: it has a homotopy left inverse
  have hsplit : (intHomology 1).map (TopCat.ofHom dirMap) ≫
      (intHomology 1).map (TopCat.ofHom secMap) = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨retractHomotopy⟩
  have hmono : Mono ((intHomology 1).map (TopCat.ofHom dirMap)) := mono_of_mono_fac hsplit
  -- the direction map intertwines the power map with the power map of the circle
  have hcomm : (intHomology 1).map (TopCat.ofHom dirMap) ≫ (intHomology 1).map (TopCat.ofHom
        (⟨fun u : Circle => u ^ q, continuous_zpow q⟩ : C(Circle, Circle))) =
      (intHomology 1).map (TopCat.ofHom (restrictPair (powerMap q) hW)) ≫
        (intHomology 1).map (TopCat.ofHom dirMap) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext x
    change ((dirMap x ^ q : Circle) : ℂ) = (dirMap ⟨powerMap q x.1, hW x.2⟩ : ℂ)
    have hn : (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
    rw [Circle.coe_zpow]
    change ((x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)) ^ q =
      powC q ((x.1 : EuclideanSpace ℂ (Fin 2)) 1) /
        (‖powC q ((x.1 : EuclideanSpace ℂ (Fin 2)) 1)‖ : ℂ)
    rw [norm_powC, powC, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hn]
  -- the power map of the circle multiplies the first homology by `q`
  have hz : (intHomology 1).map (TopCat.ofHom
      (⟨fun u : Circle => u ^ q, continuous_zpow q⟩ : C(Circle, Circle))) = q • 𝟙 _ := by
    ext a
    exact Hurewicz.circle_zpow_map ULift.moduleEquiv q a
  exact eq_zsmul_id_of_mono _ hcomm hz

/-! ### The two Mayer–Vietoris squares -/

/-- **The power map has degree `q`**: it multiplies the third integral homology of the sphere
by `q`. -/
theorem homologyMap_powerMap (q : ℤ)
    (c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (powerMap q)) 3).hom c = q • c := by
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  have hP1 : (poleP : EuclideanSpace ℂ (Fin 2)) 1 = 0 := rfl
  have hM1 : (poleM : EuclideanSpace ℂ (Fin 2)) 1 = 0 := rfl
  have hPM : poleP ≠ poleM := by
    intro h
    have h0 : (poleP : EuclideanSpace ℂ (Fin 2)) 0 = (poleM : EuclideanSpace ℂ (Fin 2)) 0 := by
      rw [h]
    have h0' : (1 : ℂ) = -1 := h0
    norm_num at h0'
  have hcirc : Set.range arcP ∪ Set.range arcM ⊆
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} :=
    range_arcP_union_range_arcM.subset
  -- the four open sets
  have oA : IsOpen ({poleM}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
    isOpen_compl_singleton
  have oB : IsOpen ({poleP}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
    isOpen_compl_singleton
  have oA' : IsOpen ((Set.range arcP)ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
    (isCompact_range arcP.continuous).isClosed.isOpen_compl
  have oB' : IsOpen ((Set.range arcM)ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
    (isCompact_range arcM.continuous).isClosed.isOpen_compl
  -- they are acyclic
  have aA := SingularHomology.isAcyclic_compl_singleton_of_homeomorph_sphere
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 3) e poleM
  have aB := SingularHomology.isAcyclic_compl_singleton_of_homeomorph_sphere
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 3) e poleP
  have aA' := SingularHomology.isAcyclic_compl_range_arc_of_homeomorph_sphere
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 3) e arcP arcP_injective
  have aB' := SingularHomology.isAcyclic_compl_range_arc_of_homeomorph_sphere
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 3) e arcM arcM_injective
  -- the power map preserves them
  have fA : Set.MapsTo (powerMap q)
      ({poleM}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) {poleM}ᶜ :=
    mapsTo_powerMap_compl q (by rintro x rfl; exact hM1)
  have fB : Set.MapsTo (powerMap q)
      ({poleP}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) {poleP}ᶜ :=
    mapsTo_powerMap_compl q (by rintro x rfl; exact hP1)
  have fA' : Set.MapsTo (powerMap q)
      ((Set.range arcP)ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (Set.range arcP)ᶜ :=
    mapsTo_powerMap_compl q (Set.subset_union_left.trans hcirc)
  have fB' : Set.MapsTo (powerMap q)
      ((Set.range arcM)ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (Set.range arcM)ᶜ :=
    mapsTo_powerMap_compl q (Set.subset_union_right.trans hcirc)
  -- the three equalities of sets
  have e1 : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} =
      (Set.range arcP)ᶜ ∩ (Set.range arcM)ᶜ := by
    rw [← Set.compl_union, range_arcP_union_range_arcM]
    rfl
  have e2 : ((Set.range arcP)ᶜ ∪ (Set.range arcM)ᶜ :
      Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) = {poleM}ᶜ ∩ {poleP}ᶜ := by
    rw [← Set.compl_inter, range_arcP_inter_range_arcM, ← Set.compl_union]
    congr 1
    exact Set.pair_comm _ _
  have e3 : ({poleM}ᶜ ∪ {poleP}ᶜ : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) = Set.univ := by
    rw [← Set.compl_inter, Set.compl_univ_iff, Set.singleton_inter_eq_empty]
    exact fun h => hPM (Set.mem_singleton_iff.1 h).symm
  -- the first homology of the complement of the circle
  have hW : Set.MapsTo (powerMap q)
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0}
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0} :=
    mapsTo_powerMap_compl q
      (P := {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 1 = 0}) subset_rfl
  have h1 := map_restrictPair_congr (powerMap q) e1 1 q hW (fA'.inter_inter fB')
    (map_powerMap_setOf_ne q hW)
  -- the first Mayer–Vietoris square
  have h2 := map_union_eq_zsmul (powerMap q) oA' oB' fA' fB' 1 (aA'.2 2 (by norm_num))
    (aB'.2 2 (by norm_num)) q (fA'.inter_inter fB') (fA'.union_union fB') h1
  have h2' := map_restrictPair_congr (powerMap q) e2 2 q (fA'.union_union fB')
    (fA.inter_inter fB) h2
  -- the second Mayer–Vietoris square
  have h3 := map_union_eq_zsmul (powerMap q) oA oB fA fB 2 (aA.2 3 (by norm_num))
    (aB.2 3 (by norm_num)) q (fA.inter_inter fB) (fA.union_union fB) h2'
  exact homologyMap_eq_zsmul_of_univ (powerMap q) e3 3 q (fA.union_union fB) h3 c

end Degree

end Manifold3.ComplexSphere
