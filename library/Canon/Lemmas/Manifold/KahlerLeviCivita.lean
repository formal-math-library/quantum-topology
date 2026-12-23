/-
The Levi-Civita connection of a Kähler structure.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm
import Canon.Lemmas.Manifold.LeviCivitaCurvature
import Canon.Lemmas.Manifold.LeviCivitaSmooth
import Canon.Lemmas.FurtherNotions.ExplicitFormula.KahlerMetric

/-!
# The Levi-Civita connection of a Kähler structure

The complex structure of a Kähler manifold is parallel for the Levi-Civita connection of its
metric, because the Kähler form is closed and the Nijenhuis tensor vanishes.  So every Kähler
structure has a Kähler connection, the Levi-Civita connection.

## Main results

* `SymplecticForm.exists_mfderiv_apply`: the derivative of a symplectic form on two fields.
* `Manifold.leviCivita.exists_covariantDerivative`: **the Levi-Civita connection**.
* `Manifold.KahlerStructure.leviCivita_J`: **the complex structure is parallel**.
* `Manifold.KahlerStructure.exists_kahlerConnection`: **the Kähler connection**.
* `Manifold.KahlerStructure.exists_kahlerConnection_unique`: there is only one.
-/

open Bundle Filter Manifold.leviCivita VectorField
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The derivative of a symplectic form on two fields, in the chart at the point; its first summand
has the cyclic sum `0`. -/
theorem SymplecticForm.exists_mfderiv_apply (σ : SymplecticForm (𝓡 n) M) (x : M) :
    ∃ D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ u v w, D u v w + D v w u + D w u v = 0) ∧
      ∀ Y Z : Π x : M, TangentSpace (𝓡 n) x,
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) →
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) →
        ∀ u : TangentSpace (𝓡 n) x,
        (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => σ.toFun y ![Y y, Z y]) x u) =
          D u (Y x) (Z x) +
          σ.toFun x ![fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) u, Z x] +
          σ.toFun x ![Y x, fderiv ℝ (chartField Z x) (extChartAt (𝓡 n) x x) u] := by
  obtain ⟨B, hB⟩ := EmbeddedContact.exists_pairing (E := EuclideanSpace ℝ (Fin n))
  have hr : Set.range (𝓡 n) = Set.univ := by simp
  set f := Manifold.localTwoForm (𝓡 n) M σ.toFun x with hf
  set z₀ := extChartAt (𝓡 n) x x with hz₀
  have hfd : DifferentiableAt ℝ f z₀ := by
    have h := (σ.contDiffWithinAt x).differentiableWithinAt (by simp)
    rwa [hr, differentiableWithinAt_univ] at h
  have hG : DifferentiableAt ℝ (fun z => B (f z)) z₀ := B.differentiableAt.comp z₀ hfd
  refine ⟨fun u v w => fderiv ℝ (fun z => B (f z)) z₀ u v w, fun u v w => ?_,
    fun Y Z hY hZ u => ?_⟩
  · have h1 := σ.closed x
    rw [hr, extDerivWithin_univ] at h1
    have h2 := FurtherTheory.Faithful.extDeriv_twoForm_apply hfd ![u, v, w]
    have h3 : ∀ a b c : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun z => f z ![b, c]) z₀ a =
        fderiv ℝ (fun z => B (f z)) z₀ a b c := fun a b c => by
      have h4 := ((hG.hasFDerivAt.clm_apply (hasFDerivAt_const b z₀)).clm_apply
        (hasFDerivAt_const c z₀)).fderiv
      simp only [hB] at h4
      rw [h4]
      simp
    rw [h1, h3, h3, h3] at h2
    exact h2.symm
  · have hy := differentiableAt_chartField (hY.mdifferentiableAt (by simp) (x := x))
    have hz := differentiableAt_chartField (hZ.mdifferentiableAt (by simp) (x := x))
    have he : (fun z => σ.toFun ((extChartAt (𝓡 n) x).symm z)
        ![Y ((extChartAt (𝓡 n) x).symm z), Z ((extChartAt (𝓡 n) x).symm z)]) =ᶠ[𝓝 z₀]
        fun z => B (f z) (chartField Y x z) (chartField Z x z) := by
      refine eventually_of_mem (extChartAt_target_mem_nhds x) fun z hz => ?_
      have h1 := σ.apply_eq_localTwoForm x (y := (extChartAt (𝓡 n) x).symm z)
        (by simpa using (extChartAt (𝓡 n) x).map_target hz) (Y _) (Z _)
      rw [(extChartAt (𝓡 n) x).right_inv hz] at h1
      exact h1.trans (hB _ _ _).symm
    have h1 := (σ.contMDiffAt_apply (hY x) (hZ x)).mdifferentiableAt (by simp)
    have h2 : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => σ.toFun y ![Y y, Z y]) x u) =
        fderiv ℝ (fun z => B (f z) (chartField Y x z) (chartField Z x z)) z₀ u := by
      rw [h1.mfderiv, ← he.fderiv_eq]
      simp [writtenInExtChartAt, Function.comp_def]
      rfl
    have h3 := ((hG.hasFDerivAt.clm_apply hy.hasFDerivAt).clm_apply hz.hasFDerivAt).fderiv
    have h4 : ∀ v w : TangentSpace (𝓡 n) x, σ.toFun x ![v, w] = B (f z₀) v w := fun v w => by
      have h5 : ∀ v : TangentSpace (𝓡 n) x,
          (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x ⟨x, v⟩).2 = v :=
        fun v => tangentCoordChange_self (mem_extChartAt_source x)
      have h6 := σ.apply_eq_localTwoForm x (mem_chart_source _ x) v w
      rw [h5, h5] at h6
      exact h6.trans (hB _ _ _).symm
    let v : EuclideanSpace ℝ (Fin n) := u
    have h7 : fderiv ℝ (fun z => B (f z) (chartField Y x z) (chartField Z x z)) z₀ v =
        fderiv ℝ (fun z => B (f z)) z₀ v (chartField Y x z₀) (chartField Z x z₀) +
          B (f z₀) (fderiv ℝ (chartField Y x) z₀ v) (chartField Z x z₀) +
          B (f z₀) (chartField Y x z₀) (fderiv ℝ (chartField Z x) z₀ v) := by
      rw [h3]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hz₀]
      abel
    rw [hz₀, chartField_self, chartField_self] at h7
    exact h2.trans (h7.trans (congrArg₂ (· + ·) (congrArg _ (h4 _ _).symm) (h4 _ _).symm))

namespace Manifold

variable {γ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

variable (γ) in
/-- **The Levi-Civita connection** as a covariant derivative. -/
theorem leviCivita.exists_covariantDerivative :
    ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _), ∀ Y x v, cov Y x v = leviCivita γ Y x v := by
  let C : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) := fun x =>
    Riemannian.christoffelCLM (chartMetric γ x) (extChartAt (𝓡 n) x x)
  let L (Y : Π x : M, TangentSpace (𝓡 n) x) (x : M) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) + (C x).flip (Y x)
  refine ⟨⟨L, fun {Y Z x} hY hZ _ => ?_, fun {Y f x} hY hf _ => ?_⟩, fun Y x v => rfl⟩
  · have h : chartField (Y + Z) x = chartField Y x + chartField Z x :=
      funext fun z => map_add _ _ _
    have h1 : (C x).flip ((Y + Z) x) = (C x).flip (Y x) + (C x).flip (Z x) := map_add _ _ _
    change fderiv ℝ (chartField (Y + Z) x) _ + (C x).flip ((Y + Z) x) = L Y x + L Z x
    rw [h, h1, fderiv_add (differentiableAt_chartField hY) (differentiableAt_chartField hZ),
      add_add_add_comm]
  · have hfd : DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z))
        (extChartAt (𝓡 n) x x) := by
      have h := hf
      rw [mdifferentiableAt_iff] at h
      simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq,
        differentiableWithinAt_univ] using h.2
    have hm : ∀ v : EuclideanSpace ℝ (Fin n), (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) =
        fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) (extChartAt (𝓡 n) x x) v := fun v => by
      rw [hf.mfderiv]
      simp [writtenInExtChartAt, Function.comp_def]
      rfl
    have h : chartField (f • Y) x =
        fun z => f ((extChartAt (𝓡 n) x).symm z) • chartField Y x z :=
      funext fun z => (tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) x).symm z) x
        ((extChartAt (𝓡 n) x).symm z)).map_smul (f _) (Y _)
    have h1 : (C x).flip ((f • Y) x) = f x • (C x).flip (Y x) :=
      (C x).flip.map_smul (f x) (Y x)
    refine ContinuousLinearMap.ext fun v => ?_
    let u : EuclideanSpace ℝ (Fin n) := v
    have h2 : fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z) • chartField Y x z)
        (extChartAt (𝓡 n) x x) u = f x • fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) u +
          fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) (extChartAt (𝓡 n) x x) u •
            (show EuclideanSpace ℝ (Fin n) from Y x) := by
      rw [fderiv_fun_smul hfd (differentiableAt_chartField hY), chartField_self, extChartAt_to_inv]
      rfl
    have h3 : L (f • Y) x u = f x • L Y x u + fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z))
        (extChartAt (𝓡 n) x x) u • (show EuclideanSpace ℝ (Fin n) from Y x) := by
      change (fderiv ℝ (chartField (f • Y) x) _ + (C x).flip ((f • Y) x)) u = f x •
        (fderiv ℝ (chartField Y x) (extChartAt (𝓡 n) x x) u + (C x).flip (Y x) u) + _
      rw [h, h1, add_apply, h2, smul_apply, smul_add, add_right_comm]
    rw [← hm] at h3
    exact h3

namespace KahlerStructure

variable {Ω : Π x : M, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ}
  (K : KahlerStructure (𝓡 n) Ω)

/-- **The complex structure is parallel** for the Levi-Civita connection of the metric. -/
theorem leviCivita_J [T2Space M] (hγ : ∀ x X Y, γ.inner x X Y = Ω x X (K.J x Y))
    {Y : Π x : M, TangentSpace (𝓡 n) x}
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    (x : M) (v : TangentSpace (𝓡 n) x) :
    leviCivita γ (fun y => K.J y (Y y)) x v = K.J x (leviCivita γ Y x v) := by
  obtain ⟨cov, hcov⟩ := leviCivita.exists_covariantDerivative γ
  let S := {X : Π x : M, TangentSpace (𝓡 n) x //
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)}
  let J : S → S := fun X => ⟨fun y => K.J y (X.1 y), K.contMDiff_J X.1 X.2⟩
  have hd : ∀ X : S, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X.1 x⟩ : TangentBundle (𝓡 n) M)) x := fun X => X.2.mdifferentiableAt (by simp)
  let D : S → S → TangentSpace (𝓡 n) x := fun X Y => leviCivita γ Y.1 x (X.1 x)
  let a : S → S → S → ℝ := fun X Y Z => γ.inner x (D X (J Y) - K.J x (D X Y)) (Z.1 x)
  have hJ : ∀ u w : TangentSpace (𝓡 n) x, γ.inner x (K.J x u) w = Ω x u w := fun u w => by
    rw [hγ, K.Ω_J]
  have hJ' : ∀ u w : TangentSpace (𝓡 n) x, γ.inner x u (K.J x w) = -Ω x u w := fun u w => by
    rw [hγ, K.J_J, map_neg]
  have ha : ∀ X Y Z, a X Y Z = γ.inner x (D X (J Y)) (Z.1 x) - Ω x (D X Y) (Z.1 x) :=
    fun X Y Z => by
      rw [← hJ, ← sub_apply, ← map_sub]
  have hm : ∀ X Y Z : S, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => γ.inner y (Y.1 y) (Z.1 y)) x
      (X.1 x)) = γ.inner x (D X Y) (Z.1 x) + γ.inner x (Y.1 x) (D X Z) := fun X Y Z =>
    mfderiv_inner_eq_leviCivita γ (hd Y) (hd Z) (by
      simp only [hγ]
      exact (K.contMDiff_metric Y.2 Z.2).mdifferentiableAt (by simp)) _
  have h1 : ∀ X Y Z, a X Y Z = -a X Z Y := fun X Y Z => by
    have e1 := hm X (J Y) Z
    have e2 := hm X Y (J Z)
    have e3 : (fun y => γ.inner y ((J Y).1 y) (Z.1 y)) =
        -fun y => γ.inner y (Y.1 y) ((J Z).1 y) := funext fun y => by
      change γ.inner y (K.J y (Y.1 y)) (Z.1 y) = -γ.inner y (Y.1 y) (K.J y (Z.1 y))
      rw [hγ, hγ, K.Ω_J, K.J_J, map_neg, neg_neg]
    have e4 : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => γ.inner y ((J Y).1 y) (Z.1 y)) x (X.1 x)) =
        -(show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => γ.inner y (Y.1 y) ((J Z).1 y)) x (X.1 x)) := by
      rw [e3, mfderiv_neg]
      rfl
    rw [e1, e2] at e4
    have e5 : γ.inner x ((J Y).1 x) (D X Z) = Ω x (Y.1 x) (D X Z) := hJ _ _
    have e6 : γ.inner x (D X Y) ((J Z).1 x) = -Ω x (D X Y) (Z.1 x) := hJ' _ _
    rw [ha, ha, γ.symm x (D X (J Z))]
    linarith [K.form_swap x (Y.1 x) (D X Z)]
  have h2 : ∀ X Y Z, a X (J Y) Z = a X Y (J Z) := fun X Y Z => by
    have e1 : D X (J (J Y)) = -D X Y := by
      have e2 : (J (J Y)).1 = (-1 : ℝ) • Y.1 := funext fun y => by
        rw [Pi.smul_apply, neg_one_smul]
        exact K.J_J y (Y.1 y)
      have e3 := cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) (hd Y)
      have e4 := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L (X.1 x)) e3
      simp only [D]
      rw [e2, ← hcov, ← hcov]
      exact e4.trans (neg_one_smul ℝ _)
    have e5 : γ.inner x (D X (J Y)) ((J Z).1 x) = -Ω x (D X (J Y)) (Z.1 x) := hJ' _ _
    have e6 : Ω x (D X Y) ((J Z).1 x) = γ.inner x (D X Y) (Z.1 x) := (hγ _ _ _).symm
    rw [ha, ha, e1, e5, e6, map_neg, neg_apply]
    ring
  have h3 : ∀ X Y Z, a X Y Z + a Y Z X + a Z X Y = 0 := fun X Y Z => by
    obtain ⟨F, hF, hF'⟩ := K.symplecticForm.exists_mfderiv_apply x
    let G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      Riemannian.christoffel (chartMetric γ x) (extChartAt (𝓡 n) x x)
    let G (u w : TangentSpace (𝓡 n) x) : TangentSpace (𝓡 n) x := G₀ u w
    have hG : ∀ u w, G u w = G w u := Riemannian.christoffel_comm (chartMetric_symm γ x) _
    have e1 : ∀ X Y Z : S, a X Y Z = F (X.1 x) (Y.1 x) (Z.1 x) - Ω x (G (X.1 x) (Y.1 x)) (Z.1 x) +
        Ω x (G (X.1 x) (Z.1 x)) (Y.1 x) := fun X Y Z => by
      let d (Y : S) : TangentSpace (𝓡 n) x :=
        fderiv ℝ (chartField Y.1 x) (extChartAt (𝓡 n) x x) (X.1 x)
      have e2 : ∀ Y : S, D X Y = d Y + G (X.1 x) (Y.1 x) := fun Y => rfl
      have e3 : (fun y => K.symplecticForm.toFun y ![Y.1 y, Z.1 y]) =
          fun y => γ.inner y ((J Y).1 y) (Z.1 y) := funext fun y => by
        rw [K.symplecticForm_apply]
        exact ((hγ _ _ _).trans (K.Ω_J _ _ _)).symm
      have e4 : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ) (fun y => γ.inner y ((J Y).1 y) (Z.1 y)) x
          (X.1 x)) = F (X.1 x) (Y.1 x) (Z.1 x) + Ω x (d Y) (Z.1 x) + Ω x (Y.1 x) (d Z) := by
        rw [← e3]
        exact (hF' Y.1 Z.1 Y.2 Z.2 (X.1 x)).trans (congrArg₂ (· + ·)
          (congrArg _ (K.symplecticForm_apply _ _ _)) (K.symplecticForm_apply _ _ _))
      have e5 : γ.inner x ((J Y).1 x) (D X Z) = Ω x (Y.1 x) (D X Z) := hJ _ _
      have e6 := hm X (J Y) Z
      have e7 := K.form_swap x (Y.1 x) (G (X.1 x) (Z.1 x))
      rw [e4, e5, e2 Z, map_add] at e6
      rw [ha, e2 Y, map_add, add_apply]
      linarith
    have e8 := hF (X.1 x) (Y.1 x) (Z.1 x)
    rw [e1, e1, e1, hG (Y.1 x) (X.1 x), hG (Z.1 x) (Y.1 x), hG (X.1 x) (Z.1 x)]
    linarith
  have h4 : ∀ X Y Z, a (J X) Y Z + a X Y (J Z) = a (J Y) X Z + a Y X (J Z) := fun X Y Z => by
    have e1 : D (J X) (J Y) - D (J Y) (J X) - K.J x (D (J X) Y - D Y (J X)) -
        K.J x (D X (J Y) - D (J Y) X) - (D X Y - D Y X) = 0 := by
      simp only [D, leviCivita_sub_leviCivita]
      exact K.nijenhuis X.1 Y.1 X.2 Y.2 x
    have e2 := congrArg (fun u => γ.inner x u (Z.1 x)) e1
    simp only [map_sub, sub_apply, map_zero, zero_apply, hJ] at e2
    have e3 : ∀ X Y : S, a X Y (J Z) = -Ω x (D X (J Y)) (Z.1 x) - γ.inner x (D X Y) (Z.1 x) :=
      fun X Y => (ha _ _ _).trans (congrArg₂ (· - ·) (hJ' _ _) (hγ _ _ _).symm)
    rw [e3, e3, ha, ha]
    linarith
  have h5 : ∀ X Y Z, a X Y (J (J Z)) = -a X Y Z := fun X Y Z => by
    change γ.inner x _ (K.J x (K.J x (Z.1 x))) = _
    rw [K.J_J, map_neg]
  have h6 : ∀ X Y Z, a (J X) Y Z = -a X Y (J Z) := fun X Y Z => by
    linarith [h4 X Y Z, h4 X Z Y, h4 Y Z X, h1 (J X) Y Z, h1 (J Y) X Z, h1 (J Z) X Y, h1 X Y (J Z),
      h1 Y X (J Z), h1 Z X (J Y), h2 X Y Z, h2 X Z Y, h2 Y X Z, h2 Y Z X, h2 Z X Y, h2 Z Y X]
  have h7 : ∀ X Y Z, a X Y Z = 0 := fun X Y Z => by
    linarith [h3 X Y Z, h3 (J Y) (J Z) X, h6 Y (J Z) X, h2 Y Z (J X), h5 Y Z X, h6 Z X (J Y),
      h5 Z X Y, h2 X Y (J Z), h5 X Y Z]
  obtain ⟨X, hX, hXv⟩ := exists_contMDiff_vectorField_eq (𝓡 n) v
  obtain ⟨Z, hZ, hZv⟩ := exists_contMDiff_vectorField_eq (𝓡 n)
    (leviCivita γ (fun y => K.J y (Y y)) x v - K.J x (leviCivita γ Y x v))
  by_contra hne
  refine (γ.pos x _ (sub_ne_zero.2 hne)).ne' ?_
  have h8 := h7 ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩
  simp only [a, D, J] at h8
  rwa [hXv, hZv] at h8

/-- **The Kähler connection** of a Kähler structure: the Levi-Civita connection of its metric. -/
theorem exists_kahlerConnection [T2Space M] (hγ : ∀ x X Y, γ.inner x X Y = Ω x X (K.J x Y)) :
    ∃ D : KahlerConnection K, ∀ Y x v, D.cov Y x v = leviCivita γ Y x v := by
  obtain ⟨cov, hcov⟩ := leviCivita.exists_covariantDerivative γ
  let z : M → EuclideanSpace ℝ (Fin n) := fun x => chartAt (EuclideanSpace ℝ (Fin n)) x x
  let C : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    Riemannian.christoffelCLM (chartMetric γ x)
  let Q : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).bilinearComp (C x (z x)) (C x (z x))
  refine ⟨{
    cov := cov
    contMDiff_cov := fun X Y hX hY x => ?_
    torsion_eq_zero := cov.torsion_eq_zero_iff.2 fun {X Y x} _ _ => ?_
    cov_metric := fun Y Z hY hZ x v => ?_
    cov_J := fun Y hY x v => ?_
    R := fun x => fderiv ℝ (C x) (z x) - (fderiv ℝ (C x) (z x)).flip + (Q x - (Q x).flip)
    R_apply := fun X Y Z hX hY hZ x => ?_ }, hcov⟩
  · simp only [hcov]
    exact leviCivita.contMDiffAt_apply isOpen_univ (Set.mem_univ x) hY.contMDiffOn (hX x)
  · rw [hcov, hcov]
    exact leviCivita_sub_leviCivita γ X Y x
  · have e : (fun y => Ω y (Y y) (K.J y (Z y))) = fun y => γ.inner y (Y y) (Z y) :=
      funext fun y => (hγ _ _ _).symm
    simp only [hcov, ← hγ]
    rw [e]
    exact mfderiv_inner_eq_leviCivita γ (hY.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp))
      (e ▸ (K.contMDiff_metric hY hZ).mdifferentiableAt (by simp)) v
  · rw [hcov, hcov]
    exact K.leviCivita_J hγ hY x v
  · simp only [hcov]
    refine Eq.trans ?_ (leviCivita.curvature_eq hX hY hZ x)
    refine Eq.trans ?_ ((isMetricOn_chartMetric γ x).curvature_eq
      ((chartAt _ x).map_source (mem_chart_source _ x)) (X x) (Y x) (Z x)).symm
    exact (add_sub_assoc _ _ _).symm

/-- **A Kähler structure has one Kähler connection**: any other has the same curvature, and agrees
with it on smooth fields. -/
theorem exists_kahlerConnection_unique [T2Space M] :
    ∃ D : KahlerConnection K, ∀ D' : KahlerConnection K, D'.R = D.R ∧
      ∀ Y : Π x : M, TangentSpace (𝓡 n) x,
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) →
          ∀ x v, D'.cov Y x v = D.cov Y x v := by
  obtain ⟨γ, hγ⟩ := FurtherNotions.ExplicitFormula.exists_metric K one_pos
  obtain ⟨D, hD⟩ := K.exists_kahlerConnection (γ := γ) fun x X Y => (hγ x X Y).trans (one_mul _)
  refine ⟨D, fun D' => ?_⟩
  have h : ∀ Y : Π x : M, TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) →
        ∀ x v, D'.cov Y x v = D.cov Y x v := fun Y hY x v =>
    (FurtherNotions.ExplicitFormula.leviCivita_eq hγ D' hY x v).symm.trans (hD Y x v).symm
  refine ⟨funext fun x => ?_, h⟩
  ext1 u
  ext1 v
  ext1 w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 n) u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 n) v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 n) w
  rw [D'.R_apply X Y Z hX hY hZ, D.R_apply X Y Z hX hY hZ, h Z hZ, h _ (D'.contMDiff_cov X Z hX hZ),
    h _ (D'.contMDiff_cov Y Z hY hZ)]
  simp only [h Z hZ]

end KahlerStructure

end Manifold
