/-
The first Pontryagin class of the planes of the complex lines in ℂ³.
-/
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TwoSections
import Canon.Lemmas.Manifold.P1Lift.ProjectiveLines
import Canon.FurtherNotions.PontryaginClass

/-!
# The first Pontryagin class over the complex projective plane

The planes of the complex lines of `ℂ³`, each with one more real direction, are a real vector bundle
of rank three over the complex projective plane.  Its complexification has two sections which are
independent except at one point.  So its first Pontryagin class comes from a class relative to the
other points, which near this point is given by the coefficients of the second section.

## Main definitions

* `Manifold.P1Fibre.LineSum`: the bundle.
* `Manifold.P1Fibre.offPoint`: the points other than `[0 : 0 : 1]`.

## Main results

* `Manifold.P1Fibre.exists_relative_pontryaginClass`: the relative class.
-/

open AlgebraicTopology Bundle CobordismProgram Kirby Module Set TopCat ComparisonTheorems.FramingNumber
open scoped ComplexConjugate

noncomputable section

namespace Manifold.P1Fibre

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- Independent real vectors are independent in the complexification. -/
theorem linearIndependent_realVector {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {ι : Type} [Fintype ι] {u : ι → T} (hu : LinearIndependent ℝ u) :
    LinearIndependent ℂ fun i => (realVector (u i) : Complexified T) := by
  refine (Fintype.linearIndependent_iff (M := Complexified T)).2 fun c hc => ?_
  have h (ℓ : T →L[ℝ] ℝ) : ∑ i, c i * (ℓ (u i) : ℂ) = 0 := by
    have h := congrArg (fun L : Complexified T => L ℓ) hc
    exact (_root_.sum_apply _ _ _).symm.trans h
  have hre : ∑ i, (c i).re • u i = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
    simpa using congrArg Complex.re (h ℓ)
  have him : ∑ i, (c i).im • u i = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
    simpa using congrArg Complex.im (h ℓ)
  exact fun i => Complex.ext (Fintype.linearIndependent_iff.1 hu _ hre i)
    (Fintype.linearIndependent_iff.1 hu _ him i)

/-- The sum of the tautological line bundle of the complex projective plane, as a real bundle, and
of the trivial line bundle. -/
abbrev LineSum : ProjectivePlane → Type :=
  TangentialFibre ((orientedGrassmannianCover 3).hom.comp lines)

/-- The vectors of the frame of a vector lie in the plane of its line. -/
theorem lineFrame_mem {v : Fin 3 → ℂ} (hv : v ≠ 0) (i : Fin 3) :
    finiteCoordinates 7 (lineFrame v i) ∈
      ((orientedGrassmannianCover 3).hom.comp lines (ProjectivePlane.mk ⟨v, hv⟩)).1 :=
  Submodule.subset_span (mem_range_self i)

/-- The multiples of a vector lie in the plane of its line. -/
theorem realCoords_smul_mem {v : Fin 3 → ℂ} (hv : v ≠ 0) (a : ℂ) :
    finiteCoordinates 7 (realCoords (a • v)) ∈
      ((orientedGrassmannianCover 3).hom.comp lines (ProjectivePlane.mk ⟨v, hv⟩)).1 := by
  have h := congrArg (finiteCoordinates 7) (lineFrame_smul a v 1)
  rw [map_sum] at h
  exact h ▸ Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (lineFrame_mem hv i)

/-- The sum of the squares of the absolute values of the coordinates. -/
def normSum (v : Fin 3 → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem normSum_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) : normSum v ≠ 0 := fun h =>
  hv (funext fun i => Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h i
      (Finset.mem_univ i)))

/-- The orthogonal projection of a unit vector of `ℂ³` to a complex line. -/
def lineProj (k : Fin 3) : ProjectivePlane → Fin 3 → ℂ :=
  Projectivization.lift (fun v : {v : Fin 3 → ℂ // v ≠ 0} => (conj (v.1 k) / normSum v.1) • v.1)
    fun a b t h => by
      have ht : t ≠ 0 := fun ht => a.2 (by rw [h, ht, zero_smul])
      have hb : (normSum b.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normSum_ne_zero b.2)
      have hn : normSum (t • b.1) = Complex.normSq t * normSum b.1 := by
        simp [normSum, Finset.mul_sum]
      have hnt : (Complex.normSq t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 ht).ne'
      rw [h, hn, smul_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      congr 1
      push_cast
      field_simp
      rw [← Complex.mul_conj]
      ring

theorem lineProj_mk (k : Fin 3) (v : {v : Fin 3 → ℂ // v ≠ 0}) :
    lineProj k (ProjectivePlane.mk v) = (conj (v.1 k) / normSum v.1) • v.1 :=
  rfl

theorem continuous_normSum : Continuous normSum :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem continuous_lineProj (k : Fin 3) : Continuous (lineProj k) :=
  continuous_coinduced_dom.2 (((Complex.continuous_conj.comp
    ((continuous_apply k).comp continuous_subtype_val)).div
      (Complex.continuous_ofReal.comp (continuous_normSum.comp continuous_subtype_val))
        fun v => Complex.ofReal_ne_zero.2 (normSum_ne_zero v.2)).smul continuous_subtype_val)

/-- The vector of the bundle with given real coordinates. -/
def lineVector {y : ProjectivePlane} (x : EuclideanSpace ℝ (Fin 7))
    (hx : finiteCoordinates 7 x ∈ ((orientedGrassmannianCover 3).hom.comp lines y).1) : LineSum y :=
  ⟨finiteCoordinates 7 x, hx⟩

/-- A family of vectors of the bundle is continuous when its coordinates are. -/
theorem continuous_lineVector {Z : Type} [TopologicalSpace Z] {g : Z → ProjectivePlane}
    (hg : Continuous g) {x : Z → EuclideanSpace ℝ (Fin 7)} (hx : Continuous x)
    (h : ∀ z, finiteCoordinates 7 (x z) ∈ ((orientedGrassmannianCover 3).hom.comp lines (g z)).1) :
    Continuous fun z => (⟨g z, lineVector (x z) (h z)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 3)) LineSum) := by
  refine continuous_induced_rng.2 (hg.prodMk (continuous_pi fun m => ?_))
  change Continuous fun z => finiteCoordinates 7 (x z) m
  simp only [finiteCoordinates_apply]
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp hx
  · exact continuous_const

/-! ### Two sections of the complexification -/

theorem single_mem (y : ProjectivePlane) : finiteCoordinates 7 (EuclideanSpace.single 0 1) ∈
    ((orientedGrassmannianCover 3).hom.comp lines y).1 := by
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  exact lineFrame_mem v.2 0

theorem lineProj_mem (k : Fin 3) (y : ProjectivePlane) :
    finiteCoordinates 7 (realCoords (lineProj k y)) ∈
      ((orientedGrassmannianCover 3).hom.comp lines y).1 := by
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  exact realCoords_smul_mem v.2 _

/-- The section of the trivial line bundle. -/
def unitSection (y : ProjectivePlane) : Complexified (LineSum y) :=
  realVector (lineVector _ (single_mem y))

/-- A section of the complexified tautological line bundle. -/
def lineSection (y : ProjectivePlane) : Complexified (LineSum y) :=
  realVector (lineVector _ (lineProj_mem 0 y)) +
    Complex.I • realVector (lineVector _ (lineProj_mem 1 y))

/-- The frame of the complexified tautological line bundle at a vector. -/
def dualFrame {y : ProjectivePlane} {v : {v : Fin 3 → ℂ // v ≠ 0}} (h : y = ProjectivePlane.mk v)
    (i : Fin 2) : Complexified (LineSum y) :=
  realVector (lineVector (realCoords ((![1, Complex.I] i / (normSum v.1 : ℂ)) • v.1))
    (h ▸ realCoords_smul_mem v.2 _))

/-- The coefficients of the section in the frame. -/
def coefficients (v : Fin 3 → ℂ) : Fin 2 → ℂ :=
  ![⟨(v 0).re, (v 1).re⟩, ⟨-(v 0).im, -(v 1).im⟩]

/-- The projection of a unit vector in the real frame of a line. -/
theorem lineVector_lineProj {v : Fin 3 → ℂ} (hv : v ≠ 0) (k : Fin 3) :
    lineVector _ (lineProj_mem k (ProjectivePlane.mk ⟨v, hv⟩)) =
      (v k).re • lineVector _ (realCoords_smul_mem hv (1 / normSum v)) +
        (-(v k).im) • lineVector _ (realCoords_smul_mem hv (Complex.I / normSum v)) := by
  refine Subtype.ext (?_ : finiteCoordinates 7 _ = (v k).re • finiteCoordinates 7 _ +
    (-(v k).im) • finiteCoordinates 7 _)
  rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  refine congrArg _ (congrArg _ ?_)
  rw [lineProj_mk]
  have h : conj (v k) = (v k).re - (v k).im * Complex.I := by apply Complex.ext <;> simp
  refine funext fun i => ?_
  simp only [h, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem lineSection_eq {y : ProjectivePlane} {v : {v : Fin 3 → ℂ // v ≠ 0}}
    (h : y = ProjectivePlane.mk v) :
    lineSection y = coefficients v.1 0 • dualFrame h 0 + coefficients v.1 1 • dualFrame h 1 := by
  subst h
  obtain ⟨v, hv⟩ := v
  refine ContinuousLinearMap.ext fun ℓ => ?_
  have h (k : Fin 3) := (congrArg ℓ (lineVector_lineProj hv k)).trans ((ℓ.map_add _ _).trans
    (congrArg₂ (· + ·) (ℓ.map_smul _ _) (ℓ.map_smul _ _)))
  change (ℓ _ : ℂ) + Complex.I * (ℓ _ : ℂ) =
    coefficients v 0 * (ℓ (lineVector _ (realCoords_smul_mem hv (1 / normSum v))) : ℂ) +
      coefficients v 1 * (ℓ (lineVector _ (realCoords_smul_mem hv (Complex.I / normSum v))) : ℂ)
  rw [h 0, h 1]
  generalize ℓ (lineVector _ (realCoords_smul_mem hv (1 / normSum v))) = x
  generalize ℓ (lineVector _ (realCoords_smul_mem hv (Complex.I / normSum v))) = y
  apply Complex.ext <;> simp [coefficients]

theorem linearIndependent_dualFrame {y : ProjectivePlane} {v : {v : Fin 3 → ℂ // v ≠ 0}}
    (h : y = ProjectivePlane.mk v) :
    LinearIndependent ℂ ![unitSection y, dualFrame h 0, dualFrame h 1] := by
  subst h
  obtain ⟨v, hv⟩ := v
  have hd : (1 / (normSum v : ℂ)) • v ≠ 0 :=
    smul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.2 (normSum_ne_zero hv))) hv
  have hI : Complex.I • (1 / (normSum v : ℂ)) • v = (Complex.I / (normSum v : ℂ)) • v := by
    rw [smul_smul, mul_one_div]
  have h := (linearIndependent_lineFrame hd).map' (finiteCoordinates 7)
    (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective 7))
  have h' : LinearIndependent ℝ ![lineVector _ (single_mem (ProjectivePlane.mk ⟨v, hv⟩)),
      lineVector _ (realCoords_smul_mem hv (1 / normSum v)),
      lineVector _ (realCoords_smul_mem hv (Complex.I / normSum v))] := by
    let P := ((orientedGrassmannianCover 3).hom.comp lines (ProjectivePlane.mk ⟨v, hv⟩)).1
    let u : Fin 3 → P := ![⟨_, single_mem _⟩, ⟨_, realCoords_smul_mem hv (1 / normSum v)⟩,
      ⟨_, realCoords_smul_mem hv (Complex.I / normSum v)⟩]
    have hu : P.subtype ∘ u = finiteCoordinates 7 ∘ lineFrame ((1 / (normSum v : ℂ)) • v) :=
      funext fun i => by
        fin_cases i
        exacts [rfl, rfl, congrArg (fun x => finiteCoordinates 7 (realCoords x)) hI.symm]
    exact LinearIndependent.of_comp P.subtype (hu ▸ h)
  convert linearIndependent_realVector h' using 1
  exact funext fun i => by fin_cases i <;> rfl

/-- The points of the complex projective plane other than `[0 : 0 : 1]`. -/
def offPoint : Set ProjectivePlane := {y | lineProj 0 y ≠ 0 ∨ lineProj 1 y ≠ 0}

theorem mk_mem_offPoint {v : {v : Fin 3 → ℂ // v ≠ 0}} :
    ProjectivePlane.mk v ∈ offPoint ↔ v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  have h (k : Fin 3) : lineProj k (ProjectivePlane.mk v) ≠ 0 ↔ v.1 k ≠ 0 := by
    rw [lineProj_mk, smul_ne_zero_iff, div_ne_zero_iff, map_ne_zero]
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, Complex.ofReal_ne_zero.2 (normSum_ne_zero v.2)⟩, v.2⟩⟩
  exact or_congr (h 0) (h 1)

/-- The coefficients vanish together with the first two coordinates. -/
theorem coefficients_ne_zero {v : Fin 3 → ℂ} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) : coefficients v ≠ 0 := by
  intro h
  have h0 : coefficients v 0 = 0 := congrFun h 0
  have h1 : coefficients v 1 = 0 := congrFun h 1
  have hre0 := congrArg Complex.re h0
  have him0 := congrArg Complex.im h0
  have hre1 := congrArg Complex.re h1
  have him1 := congrArg Complex.im h1
  rcases hv with hv | hv
  · exact hv (Complex.ext hre0 (neg_eq_zero.1 hre1))
  · exact hv (Complex.ext him0 (neg_eq_zero.1 him1))

theorem continuous_unitSection : Continuous fun y => (⟨y, unitSection y⟩ :
    TotalSpace (Complexified (EuclideanSpace ℝ (Fin 3))) fun b => Complexified (LineSum b)) :=
  continuous_realVector (continuous_lineVector continuous_id continuous_const _)

theorem continuous_lineSection : Continuous fun y => (⟨y, lineSection y⟩ :
    TotalSpace (Complexified (EuclideanSpace ℝ (Fin 3))) fun b => Complexified (LineSum b)) := by
  have h (k : Fin 3) := continuous_realVector (continuous_lineVector continuous_id
    (realCoords.continuous_of_finiteDimensional.comp (continuous_lineProj k)) (lineProj_mem k))
  refine (continuous_sum_smul (ι := Fin 2) continuous_id (c := fun i _ => ![1, Complex.I] i)
    (fun _ => continuous_const) fun i => h (i.castSucc)).congr fun y => ?_
  refine congrArg (TotalSpace.mk y) ?_
  rw [Fin.sum_univ_two]
  exact congrArg (· + _) (one_smul ℂ _)

theorem unitSection_ne_zero (y : ProjectivePlane) : unitSection y ≠ 0 := by
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  exact (linearIndependent_dualFrame (v := v) rfl).ne_zero 0

/-- Two vectors of a frame of three are combined to a vector independent of the third. -/
theorem linearIndependent_pair_add {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {x y z : Complexified T} (h : LinearIndependent ℂ ![x, y, z]) {c : Fin 2 → ℂ} (hc : c ≠ 0) :
    LinearIndependent ℂ ![x, c 0 • y + c 1 • z] := by
  refine (LinearIndependent.pair_iff (M := Complexified T)).2 fun a b hab => ?_
  have hz := (Fintype.linearIndependent_iff (M := Complexified T)).1 h ![a, b * c 0, b * c 1] (by
    rw [Fin.sum_univ_three, ← hab, smul_add, smul_smul, smul_smul, ← add_assoc]
    rfl)
  refine ⟨hz 0, by_contra fun hb => hc (funext fun i => ?_)⟩
  fin_cases i
  exacts [(mul_eq_zero.1 (hz 1)).resolve_left hb, (mul_eq_zero.1 (hz 2)).resolve_left hb]

theorem linearIndependent_sections {y : ProjectivePlane} (hy : y ∈ offPoint) :
    LinearIndependent ℂ ![unitSection y, lineSection y] := by
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  have h := linearIndependent_pair_add (linearIndependent_dualFrame (v := v) rfl)
    (coefficients_ne_zero (mk_mem_offPoint.1 hy))
  rwa [← lineSection_eq] at h

/-- **The first Pontryagin class of the planes of the complex lines.** Its negative comes from a
class relative to the points other than `[0 : 0 : 1]`, which is the class of the complex orientation
of `ℂ²` along the coefficients. -/
theorem exists_relative_pontryaginClass {c : singularCohomologyB ℤ ProjectivePlane ℤ 4}
    (hc : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 3)) LineSum c) :
    ∃ e : relativeCohomology ℤ ProjectivePlane ℤ offPoint 4,
      relativeCohomology.forget ℤ _ ℤ _ 4 e = -c ∧
      ∀ {Z : Type} [TopologicalSpace Z] (g : C(Z, ProjectivePlane)) {S : Set Z}
        (hg : MapsTo g S offPoint) (v : C(Z, {v : Fin 3 → ℂ // v ≠ 0}))
        (_ : ∀ z, g z = ProjectivePlane.mk (v z)) (f : C(Z, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ)
        (_ : ∀ z, f z = coefficients (v z)),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  obtain ⟨e, he, h⟩ := exists_relative_chernClass_of_two
    ((finrank_complexified (EuclideanSpace ℝ (Fin 3))).trans finrank_euclideanSpace_fin) hc
    (ContinuousMap.id _) continuous_unitSection continuous_lineSection
      unitSection_ne_zero fun _ => linearIndependent_sections
  refine ⟨e, he.trans ?_, fun {Z} _ g S hg v hv f hf hfv => ?_⟩
  · rw [singularCohomologyB.map_id]
    rfl
  · refine h g hg (fun i z => dualFrame (hv z) i) (fun i => ?_)
      (fun z => linearIndependent_dualFrame (hv z)) f hf 0 fun z => ?_
    · refine continuous_realVector (continuous_lineVector g.continuous
        (realCoords.continuous_of_finiteDimensional.comp ?_) _)
      exact (continuous_const.div (Complex.continuous_ofReal.comp (continuous_normSum.comp
        (continuous_subtype_val.comp v.continuous))) fun z =>
          Complex.ofReal_ne_zero.2 (normSum_ne_zero (v z).2)).smul
            (continuous_subtype_val.comp v.continuous)
    · have h2 := lineSection_eq (hv z)
      rw [← hfv] at h2
      exact h2.trans ((congrArg (_ + ·) (zero_smul ℂ (unitSection (g z)))).trans
        (add_zero _)).symm

end Manifold.P1Fibre
