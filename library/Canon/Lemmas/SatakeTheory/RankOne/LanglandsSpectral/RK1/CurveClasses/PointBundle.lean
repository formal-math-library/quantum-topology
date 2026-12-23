import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Invertible
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetPushforward.PointTwist
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.Symmetry
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TwoCharts

/-!
# The line bundle of a point on two charts

The ideal of a rational point `y` of a smooth projective curve is free on the two charts around
`y`, on the one avoiding `y` on `1` and on the other on the function vanishing simply at `y`.  So
the inverse of its class has a bundle with generators on the two charts whose transition function
has a logarithmic differential which is no sum of forms extending to either chart.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Stacks Project, Tag 0FLE.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isGenerator_idealModule_of_forall_dvd`.
* `AlgebraicGeometry.Autoduality.pointIdealClass_eq_mk`.
* `LanglandsSpectral.CurveClasses.exists_pointBundle`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A section of an ideal sheaf generates when, on each affine open, its function is no zero divisor
and divides every function killed. -/
theorem Scheme.Modules.isGenerator_idealModule_of_forall_dvd {Z Y : Scheme.{u}} {i : Z ⟶ Y}
    {V : Y.Opens} {a : Γ(Scheme.Modules.idealModule i, V)}
    (h : ∀ (W : Y.Opens) (hW : W ≤ V), IsAffineOpen W →
      (∀ r : Γ(Y, W), r * Y.presheaf.map (homOfLE hW).op (Scheme.Modules.idealFun i a) = 0 → r = 0)
      ∧
        ∀ r : Γ(Y, W), i.app W r = 0 →
          ∃ c, c * Y.presheaf.map (homOfLE hW).op (Scheme.Modules.idealFun i a) = r) :
    Scheme.Modules.IsGenerator (Scheme.Modules.idealModule i) a := by
  refine isGenerator_of_isAffineOpen fun W hW hWa => ⟨fun r r' he => ?_, fun m => ?_⟩
  · refine sub_eq_zero.1 ((h W hW hWa).1 _ ?_)
    rw [sub_mul, sub_eq_zero, ← Scheme.Modules.idealFun_smul_res hW r a,
      ← Scheme.Modules.idealFun_smul_res hW r' a]
    exact congrArg (Scheme.Modules.idealFun i) he
  · obtain ⟨c, hc⟩ := (h W hW hWa).2 _ (Scheme.Modules.app_idealFun i m)
    exact ⟨c, Scheme.Modules.idealModuleι_app_injective i W
      ((Scheme.Modules.idealFun_smul_res hW c a).trans hc)⟩

namespace Autoduality

open Scheme.LineClass _root_.AlgebraicGeometry.DetCohomology
  SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

/-- The class of the ideal of a rational point is that of its ideal sheaf on the curve. -/
theorem pointIdealClass_eq_mk {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (y : 𝟙_ _ ⟶ X)
    (hy : y.left ≫ X.hom = 𝟙 _) :
    pointIdealClass y = Scheme.LineClass.mk _ (isInvertible_idealModule_point hy) := by
  obtain ⟨e⟩ := nonempty_fromCurve_idealModule_iso hy (𝟙_ (Over (Spec (CommRingCat.of k))))
  have hsec : pointSection hy (𝟙_ (Over (Spec (CommRingCat.of k)))) = (lift y (𝟙 _)).left := by
    apply Limits.pullback.hom_ext
    · exact (pointSection_fst hy _).trans ((Category.id_comp _).trans
        (congrArg CommaMorphism.left (lift_fst y (𝟙 _))).symm)
    · exact (pointSection_snd hy _).trans (lift_left_snd y).symm
  have hg : graphIdealClass y =
      along (fst X (𝟙_ _)) (Scheme.LineClass.mk _ (isInvertible_idealModule_point hy)) :=
    (mk_eq_mk_iff.2 ⟨e ≪≫ eqToIso (by rw [hsec])⟩).symm
  rw [pointIdealClass, hg, along_along, lift_fst]
  exact pullback_id _

end Autoduality

end SatakeTheory.RankOne.AlgebraicGeometry

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry ClassicalLanglands CurveField
open AlgebraicSet (functionFieldAlgebra Place)
open KaehlerDifferential (D)
open AlgebraicGeometry.Scheme.Modules (idealModule idealFun IsGenerator)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [CharZero k]
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]

omit [CharZero k] in
/-- On a chart where a function vanishes simply at a point and nowhere else, its multiples are the
functions killed by the point. -/
theorem isGenerator_idealModule_of_ord_eq_one {p : Spec (CommRingCat.of k) ⟶ X.left}
    {y : closedPoints X.left} (hp : ∀ q, p q = y.1) {U : X.left.Opens} [Nonempty U]
    {a : Γ(idealModule p, U)} :
    letI := functionFieldAlgebra X.hom
    (∀ z : closedPoints X.left, z.1 ∈ U → z ≠ y →
      ord (CurveBridge.toPlace X.hom z) (germAlgHom U (idealFun p a)) = 0) →
    ord (CurveBridge.toPlace X.hom y) (germAlgHom U (idealFun p a)) = 1 →
      IsGenerator (idealModule p) a := by
  let _ := functionFieldAlgebra X.hom
  intro hz hy
  have h0 : germAlgHom U (idealFun p a) ≠ 0 := fun h => by simp [h] at hy
  refine Scheme.Modules.isGenerator_idealModule_of_forall_dvd fun W hW _ => ?_
  rcases isEmpty_or_nonempty W with hWe | _
  · have heq : ∀ r r' : Γ(X.left, W), r = r' := fun r r' =>
      X.left.sheaf.eq_of_locally_eq' (fun j : PEmpty.{u + 1} => j.elim) W (fun j => j.elim)
        (fun x hx => (hWe.false ⟨x, hx⟩).elim) r r' fun j => j.elim
    exact ⟨fun r _ => heq r 0, fun r _ => ⟨r, heq _ _⟩⟩
  have hres : germAlgHom W (X.left.presheaf.map (homOfLE hW).op (idealFun p a)) =
      germAlgHom U (idealFun p a) := X.left.presheaf.germ_res_apply _ _ _ _
  have hinj := X.left.germToFunctionField_injective W
  refine ⟨fun r hr => hinj ?_, fun r hr => ?_⟩
  · have h := congrArg (germAlgHom W) hr
    rw [map_mul, map_zero, hres, mul_eq_zero, or_iff_left h0] at h
    exact h.trans (map_zero (germAlgHom W)).symm
  obtain ⟨c, hc⟩ := (mem_range_germAlgHom_iff W
      (germAlgHom W r * (germAlgHom U (idealFun p a))⁻¹)).2 fun P hP => by
    obtain ⟨z, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    have hzW : z.1 ∈ W := not_not.1 fun h => hP ((toPlace_mem_placesOff_iff W z).2 h)
    rcases eq_or_ne (germAlgHom W r) 0 with hr0 | hr0
    · rw [hr0, zero_mul]
      exact zero_mem _
    refine mem_ring_of_ord_nonneg _ ?_
    rw [ord_mul _ hr0 (inv_ne_zero h0), ord_inv]
    have hge := (mem_ring_iff _ hr0).1 ((mem_range_germAlgHom_iff W _).1 ⟨r, rfl⟩ _ hP)
    rcases eq_or_ne z y with rfl | hne
    · have hnot : z.1 ∉ X.left.basicOpen r := fun h => by
        have h' : (default : PrimeSpectrum k) ∈ p ⁻¹ᵁ X.left.basicOpen r := by
          change p _ ∈ X.left.basicOpen r
          rw [hp]
          exact h
        rw [Scheme.preimage_basicOpen, hr, Scheme.basicOpen_zero] at h'
        exact h'
      have hne1 : ord (CurveBridge.toPlace X.hom z) (germAlgHom W r) ≠ 0 := fun h =>
        hnot ((CurveBridge.mem_basicOpen_iff_ord X.hom r z hzW).2 ⟨hr0, h⟩)
      omega
    · rw [hz z (hW hzW) hne]
      omega
  refine ⟨c, hinj ?_⟩
  change germAlgHom W (_ * _) = germAlgHom W r
  rw [map_mul, hres, hc, inv_mul_cancel_right₀ h0]

/-- **The line bundle of a rational point on two charts.** The inverse of the class of its ideal has
a bundle with generators on two affine charts with coordinates, whose transition function has a
logarithmic differential which is no sum of forms extending to either chart. -/
theorem exists_pointBundle (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ (U₁ U₂ : X.left.Opens) (_ : Nonempty U₁) (_ : Nonempty U₂) (_ : Nonempty ↑(U₁ ⊓ U₂))
      (N : X.left.Modules) (hN : N.IsInvertible) (n₁ : Γ(N, U₁)) (n₂ : Γ(N, U₂))
      (v : Γ(X.left, U₁ ⊓ U₂)ˣ),
      IsAffineOpen U₁ ∧ IsAffineOpen U₂ ∧ IsAffineOpen (U₁ ⊓ U₂) ∧ U₁ ⊔ U₂ = ⊤ ∧
      Scheme.LineClass.mk N hN = (Autoduality.pointIdealClass y)⁻¹ ∧
      IsGenerator N n₁ ∧ IsGenerator N n₂ ∧
      N.res inf_le_right n₂ = (v : Γ(X.left, U₁ ⊓ U₂)) • N.res inf_le_left n₁ ∧
      (↑v⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) v ∉
        LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
          LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) ∧
      (∀ U ∈ ({U₁, U₂, U₁ ⊓ U₂} : Set X.left.Opens),
        Nonempty (DerivedGeometry.CoordinateSystem k Γ(X.left, U) (Fin 1))) ∧
      (letI := functionFieldAlgebra X.hom
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ w ∈ (germAlgHom U₁).range, ∃ n : ℕ, w * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ w ∈ (germAlgHom U₂).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ w ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) := by
  classical
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  let p : Spec (CommRingCat.of k) ⟶ X.left := y.left
  have hy : p ≫ X.hom = 𝟙 _ := Over.w y
  have := DetCohomology.isClosedImmersion_point hy
  let q₀ : Spec (CommRingCat.of k) := (default : PrimeSpectrum k)
  have hq : ∀ q, p q = p q₀ := fun q =>
    congrArg p (Subsingleton.elim (α := PrimeSpectrum k) q q₀)
  let x : closedPoints X.left := ⟨p q₀, by
    have h := p.isClosedEmbedding.isClosed_range
    have : Nonempty (Spec (CommRingCat.of k)) := ⟨q₀⟩
    rwa [show Set.range p = {p q₀} from Set.range_eq_singleton_iff.2 hq] at h⟩
  obtain ⟨U₁, U₂, _, _, _, π, g, h₁, h₂, hW, hcov, hx₁, hx₂, hg, hzero, hone, hsum, hc, hτ⟩ :=
    exists_twoCharts x
  let I := idealModule p
  have hI : I.IsInvertible := DetCohomology.isInvertible_idealModule_point hy
  have hbot : p ⁻¹ᵁ U₁ = ⊥ := eq_bot_iff.2 fun q hqU =>
    (hx₁ (show p q₀ ∈ U₁ by rw [← hq q]; exact hqU)).elim
  have hU₁ : p.app U₁ 1 = 0 :=
    (Spec (CommRingCat.of k)).sheaf.eq_of_locally_eq'
      (fun j : PEmpty.{u + 1} => j.elim) (p ⁻¹ᵁ U₁) (fun j => j.elim)
      (fun t ht => (hbot.le ht : t ∈ (⊥ : Opens _)).elim) _ _ fun j => j.elim
  obtain ⟨e₁, he₁⟩ :=
    (Scheme.Modules.mem_range_idealModuleι_app p (1 : Γ(X.left, U₁))).2 hU₁
  replace he₁ : idealFun p e₁ = 1 := he₁
  have hgen₁ : IsGenerator I e₁ :=
    Scheme.Modules.isGenerator_idealModule_of_forall_dvd fun W hWU _ =>
      ⟨fun r hr => by rwa [he₁, map_one, mul_one] at hr,
        fun r _ => ⟨r, by rw [he₁, map_one, mul_one]⟩⟩
  have hπ : p.app U₂ π = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    refine eq_bot_iff.2 fun t ht => ?_
    rw [← Scheme.preimage_basicOpen] at ht
    have h := (CurveBridge.mem_basicOpen_iff_ord X.hom π x hx₂).1
      (show p q₀ ∈ X.left.basicOpen π by rw [← hq t]; exact ht)
    exact absurd (h.2.symm.trans hone) zero_ne_one
  obtain ⟨e₂, he₂⟩ := (Scheme.Modules.mem_range_idealModuleι_app p π).2 hπ
  replace he₂ : idealFun p e₂ = π := he₂
  have hgen₂ : IsGenerator I e₂ := isGenerator_idealModule_of_ord_eq_one hq
    (fun z hzU hne => by rw [he₂]; exact hzero z hzU hne) (by rw [he₂]; exact hone)
  have hrel : I.res inf_le_right e₂ = (g : Γ(X.left, U₁ ⊓ U₂)) • I.res inf_le_left e₁ := by
    refine Scheme.Modules.idealModuleι_app_injective p _ ?_
    show idealFun p _ = idealFun p _
    rw [Scheme.Modules.idealFun_res, Scheme.Modules.idealFun_smul_res, he₁, he₂, map_one, mul_one,
      hg]
    rfl
  have hdual : ∀ {e : Γ(I, U₁ ⊓ U₂)} (he : IsGenerator I e),
      e = (g : Γ(X.left, U₁ ⊓ U₂)) • I.res inf_le_left e₁ →
      he.dualSection =
        (↑g⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • (hgen₁.res inf_le_left).dualSection := by
    rintro _ he rfl
    exact (hgen₁.res inf_le_left).dualSection_smul g.inv_mul he
  refine ⟨U₁, U₂, inferInstance, inferInstance, inferInstance, Scheme.Modules.dual I, hI.dual,
    hgen₁.dualSection, hgen₂.dualSection, g⁻¹, h₁, h₂, hW, hcov, ?_,
    hgen₁.isGenerator_dualSection, hgen₂.isGenerator_dualSection, ?_, ?_, hc, hτ⟩
  · rw [Autoduality.pointIdealClass_eq_mk y hy, Scheme.LineClass.inv_mk]
  · rw [hgen₁.res_dualSection, hgen₂.res_dualSection]
    exact hdual _ hrel
  · refine dlog_notMem_sup h₁ h₂ hcov g⁻¹ ?_
    simp only [map_units_inv, ord_inv, Finset.sum_neg_distrib, hsum]
    norm_num

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses
