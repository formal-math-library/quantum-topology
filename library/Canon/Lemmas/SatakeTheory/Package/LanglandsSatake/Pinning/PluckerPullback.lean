import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SubstitutionChart
import Canon.Lemmas.LanglandsSatake.Pinning.CocyclePullback
import Mathlib.Tactic.Clean

/-!
# The determinant line pulled back along a family of matrices

Let `f : X ⟶ Amb_N` be a map over `k` that on an affine open `U` is, in the factor `j`, given by
the rows of a matrix `M` over the functions on `U`, of rank `d` everywhere.  Then the chart of the
columns `J` pulls back to where the minor `m_J` is invertible, the quotient of two coordinates to
the quotient of the minors, and the minors are the components of a frame on `U` of the pull-back
of the determinant line.

## Main results

* `LanglandsSatake.appLE_awayι`: functions of a chart of `Proj`.
* `LanglandsSatake.appLE_chartPoint`: quotients of coordinates at the point of a matrix.
* `LanglandsSatake.exists_frame_minors`: the frame of the minors.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Points

/-- The functions of an affine open at its spectrum. -/
theorem appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  exact (congrArg _ ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)

/-- The functions of a chart of `Proj` at the spectrum of its degree zero part. -/
theorem appLE_awayι {σ A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} {m : ℕ} (hs : s ∈ 𝒜 m) (hm : 0 < m)
    (h : ⊤ ≤ Proj.awayι 𝒜 s hs hm ⁻¹ᵁ Proj.basicOpen 𝒜 s) :
    Proj.awayToSection 𝒜 s ≫ (Proj.awayι 𝒜 s hs hm).appLE (Proj.basicOpen 𝒜 s) ⊤ h =
      (Scheme.ΓSpecIso _).inv := by
  have hD := Proj.isAffineOpen_basicOpen 𝒜 s hs hm
  have : IsIso (Proj.awayToSection 𝒜 s) := (Proj.basicOpenIsoAway 𝒜 s hs hm).isIso_hom
  have key : Spec.map (Proj.awayToSection 𝒜 s) ≫ Proj.awayι 𝒜 s hs hm = hD.fromSpec := by
    rw [Proj.awayι, ← Category.assoc, IsAffineOpen.fromSpec]
    congr 1
    rw [Iso.comp_inv_eq, Proj.basicOpenIsoSpec_hom, ← hD.isoSpec_inv_toSpecΓ_assoc
      (Spec.map (Proj.awayToSection 𝒜 s))]
    rfl
  have : IsIso ((Spec.map (Proj.awayToSection 𝒜 s)).appTop) :=
    inferInstanceAs (IsIso ((Spec.map (Proj.awayToSection 𝒜 s)).app ⊤))
  rw [← cancel_mono (Spec.map (Proj.awayToSection 𝒜 s)).appTop, Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  congr 1
  rw [← appLE_fromSpec hD (by rw [hD.fromSpec_preimage_self])]
  simp only [← key]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ h le_top]
  exact congrArg _ (Scheme.Hom.appLE_eq_app _).symm

/-- A point of a chart of `Proj` takes a function of the chart to its value. -/
private theorem appLE_specMap_awayι {σ A : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {s : A} {m : ℕ} (hs : s ∈ 𝒜 m) (hm : 0 < m)
    {R : CommRingCat.{u}} (φ : CommRingCat.of (HomogeneousLocalization.Away 𝒜 s) ⟶ R)
    (h : ⊤ ≤ (Spec.map φ ≫ Proj.awayι 𝒜 s hs hm) ⁻¹ᵁ Proj.basicOpen 𝒜 s)
    (z : HomogeneousLocalization.Away 𝒜 s) :
    (Spec.map φ ≫ Proj.awayι 𝒜 s hs hm).appLE (Proj.basicOpen 𝒜 s) ⊤ h
        ((Proj.awayToSection 𝒜 s).hom z) = (Scheme.ΓSpecIso R).inv (φ.hom z) := by
  have hc : ⊤ ≤ Proj.awayι 𝒜 s hs hm ⁻¹ᵁ Proj.basicOpen 𝒜 s :=
    fun x _ => (Proj.opensRange_awayι 𝒜 s hs hm).le ⟨x, rfl⟩
  have e : Proj.awayToSection 𝒜 s ≫ (Spec.map φ ≫ Proj.awayι 𝒜 s hs hm).appLE
      (Proj.basicOpen 𝒜 s) ⊤ h = φ ≫ (Scheme.ΓSpecIso R).inv := by
    rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hc le_top, ← Category.assoc, appLE_awayι,
      Scheme.ΓSpecIso_inv_naturality]
    exact congrArg _ (Scheme.Hom.appLE_eq_app _)
  exact ConcreteCategory.congr_hom e z

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] {ι : Type u} {d : ℕ}

/-- The point of a matrix in a chart takes a function of the chart to its value at the matrix. -/
theorem appLE_chartPoint (M : Matrix (Fin d) ι R) (J : Fin d → ι)
    (hu : IsUnit (M.submatrix id J).det)
    (h : ⊤ ≤ Grassmannian.chartPoint (k := k) M J hu ⁻¹ᵁ pluckerChart k ι d J)
    (z : HomogeneousLocalization.Away (Grassmannian.grading k ι d) (Grassmannian.coordinate J)) :
    (Grassmannian.chartPoint (k := k) M J hu).appLE (pluckerChart k ι d J) ⊤ h
        ((Proj.awayToSection (Grassmannian.grading k ι d) (Grassmannian.coordinate J)).hom z) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Grassmannian.liftPoint M (Grassmannian.isUnit_eval_coordinate hu) z) :=
  appLE_specMap_awayι (Grassmannian.grading k ι d) (Grassmannian.coordinate_mem_grading J) one_pos
    (CommRingCat.ofHom
      (Grassmannian.liftPoint (k := k) M (Grassmannian.isUnit_eval_coordinate hu)).toRingHom) h z

/-- The value of the quotient of two coordinates at a matrix is the quotient of the minors. -/
theorem liftPoint_chartCoordinate_mul (M : Matrix (Fin d) ι R) (J J' : Fin d → ι)
    (hu : IsUnit (M.submatrix id J).det) :
    Grassmannian.liftPoint (k := k) M (Grassmannian.isUnit_eval_coordinate hu)
        (Grassmannian.chartCoordinate J J') * (M.submatrix id J).det =
      (M.submatrix id J').det := by
  rw [Grassmannian.chartCoordinate, Grassmannian.liftPoint_mk, Grassmannian.eval_coordinate,
    pow_one, mul_assoc, ← Grassmannian.eval_coordinate (k := k) M J, IsUnit.val_inv_mul, mul_one]

end Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {N : ℕ} {X : Over (Spec (CommRingCat.of k))}
  {f : X ⟶ ρ.latticeAmbient N k}
  {U : X.left.Opens} (hU : IsAffineOpen U)

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

variable {d : Fin (Fintype.card (ρ.Slots j N) + 1)}
  {M₀ : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)} {J₀ : Fin d → ρ.Slots j N}
  {h₀ : IsUnit (M₀.submatrix id J₀).det}
  {C : Matrix (ρ.Slots j N) (ρ.Slots j N) Γ(X.left, U)} {hC : ∃ D, C * D = 1}
  (hq : hU.fromSpec ≫ f.left ≫ ρ.factorProjection j N =
    (Grassmannian.chartPoint (k := Γ(X.left, U)) M₀ J₀ h₀ ≫
      Grassmannian.substitution d.1 (algebraMap k Γ(X.left, U)) C hC) ≫
        ρ.factorInjection j N d)

include hq

/-- The chart of the columns `J` pulls back to where that minor is invertible. -/
theorem inf_preimage_ambientChart (J : Fin d → ρ.Slots j N) :
    U ⊓ f.left ⁻¹ᵁ ρ.ambientChart j N ⟨⟨d⟩, J⟩ =
      X.left.basicOpen ((M₀ * C).submatrix id J).det := by
  have hpre : hU.fromSpec ⁻¹ᵁ (f.left ⁻¹ᵁ ρ.ambientChart j N ⟨⟨d⟩, J⟩) =
      PrimeSpectrum.basicOpen ((M₀ * C).submatrix id J).det := by
    show hU.fromSpec ⁻¹ᵁ f.left ⁻¹ᵁ ρ.factorProjection j N ⁻¹ᵁ _ = _
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Category.assoc, hq,
      Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq, Scheme.Hom.comp_preimage,
      Grassmannian.substitution, pluckerChart, Proj.map_preimage_basicOpen,
      Grassmannian.chartPoint, Grassmannian.point_preimage_basicOpen _ _ _ _
        (GradedFunLike.map_mem _ (Grassmannian.coordinate_mem_grading J)) one_pos,
      Grassmannian.eval_substitutionHom (R := Γ(X.left, U)) rfl, Grassmannian.eval_coordinate]
    rfl
  refine Opens.ext ?_
  have h1 := congrArg (fun W : (Spec Γ(X.left, U)).Opens => (hU.fromSpec '' W : Set X.left))
    (hpre.trans (hU.fromSpec_preimage_basicOpen ((M₀ * C).submatrix id J).det).symm)
  simp only [Scheme.Hom.coe_preimage, Set.image_preimage_eq_inter_range, hU.range_fromSpec] at h1
  rw [Opens.coe_inf, Set.inter_comm]
  exact h1.trans (Set.inter_eq_left.2 (X.left.basicOpen_le _))

/-- The charts of other dimensions do not meet the open. -/
theorem inf_preimage_ambientChart_le_bot (a : ρ.ChartIndex j N) (ha : a.1 ≠ ⟨d⟩) :
    U ⊓ f.left ⁻¹ᵁ ρ.ambientChart j N a ≤ ⊥ := by
  rintro x ⟨hxU, y, -, hy⟩
  obtain ⟨w, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have hw : ρ.factorInjection j N d ((Grassmannian.chartPoint (k := Γ(X.left, U)) M₀ J₀ h₀ ≫
      Grassmannian.substitution d.1 (algebraMap k Γ(X.left, U)) C hC) w) =
      ρ.factorProjection j N (f.left (hU.fromSpec w)) :=
    (congrArg (fun m => m.base w) hq).symm
  exact ((disjoint_opensRange_sigmaι
    (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) => Grassmannian.scheme k (ρ.Slots j N) d)
    a.1.down d fun e => ha (ULift.ext _ _ e)).le_bot
      (x := ρ.factorProjection j N (f.left (hU.fromSpec w))) ⟨⟨y, hy⟩, ⟨_, hw⟩⟩).elim

/-- The quotient of two coordinates pulls back to the quotient of the minors. -/
theorem restrictFun_preimageCocycle_mul (J J' : Fin d → ρ.Slots j N) (T : X.left.Opens)
    (hTU : T ≤ U) (hJ : T ≤ f.left ⁻¹ᵁ ρ.ambientChart j N ⟨⟨d⟩, J⟩)
    (hJ' : T ≤ f.left ⁻¹ᵁ ρ.ambientChart j N ⟨⟨d⟩, J'⟩) :
    restrictFun (le_inf hJ hJ')
        (preimageCocycle f.left (ρ.determinantCocycle j N) ⟨⟨d⟩, J⟩ ⟨⟨d⟩, J'⟩) *
      restrictFun hTU ((M₀ * C).submatrix id J).det =
        restrictFun hTU ((M₀ * C).submatrix id J').det := zeta% reduceProj% clean% by
  let R := Γ(X.left, U)
  let M := M₀ * C
  let m : R := (M.submatrix id J).det
  let Tm : X.left.Opens := X.left.basicOpen m
  have hTm : T ≤ Tm := (le_inf hTU hJ).trans (inf_preimage_ambientChart hU hq J).le
  have hTmU : Tm ≤ U := X.left.basicOpen_le m
  have haff : IsAffineOpen Tm := hU.basicOpen m
  let R' := Γ(X.left, Tm)
  let res : R →+* R' := restrictFun hTmU
  let : Algebra R R' := res.toAlgebra
  have hk : (algebraMap R R').comp (algebraMap k R) = algebraMap k R' :=
    (restrictSections X hTmU).comp_algebraMap
  have hmu : IsUnit (res m) := RingedSpace.isUnit_res_basicOpen _ m
  have h₀' : IsUnit ((M₀.map res).submatrix id J₀).det := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h₀.map res
  have hdet : ∀ L : Fin d → ρ.Slots j N,
      ((M₀.map res * C.map res).submatrix id L).det = res (M.submatrix id L).det := fun L => by
    rw [← Matrix.map_mul, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hu : IsUnit ((M₀.map res * C.map res).submatrix id J).det := hdet J ▸ hmu
  let D := pluckerChart k (ρ.Slots j N) d J
  let π := ρ.factorProjection j N
  let e := ρ.factorInjection j N d
  let p := Grassmannian.chartPoint (k := k) (M₀.map res * C.map res) J hu
  have hG : haff.fromSpec ≫ f.left ≫ π = p ≫ e := by
    rw [← hU.map_fromSpec haff (homOfLE hTmU).op, Category.assoc, hq, ← Category.assoc]
    refine congrArg (· ≫ e) ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (Grassmannian.point_map (k := R) (Algebra.ofId R R') M₀ _ one_pos
      (Grassmannian.isUnit_eval_coordinate h₀))).trans ?_
    exact Grassmannian.chartPoint_substitution hk C hC _ J₀ h₀' J hu
  let r := pluckerRatio k (ρ.Slots j N) d J J'
  have hpD : ⊤ ≤ p ⁻¹ᵁ D := by
    simp only [p, Grassmannian.chartPoint, D, pluckerChart]
    rw [Grassmannian.point_preimage_basicOpen _ _ _ _
      (Grassmannian.coordinate_mem_grading J) one_pos, Grassmannian.eval_coordinate]
    exact fun x _ hx => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  have hsrc : Tm ≤ (f.left ≫ π) ⁻¹ᵁ (e ''ᵁ D) :=
    (inf_preimage_ambientChart hU hq J).ge.trans inf_le_right
  let v : R' := ((f.left ≫ π).appLE (e ''ᵁ D) Tm hsrc).hom ((e.appIso D).inv r)
  have hv : v = Grassmannian.liftPoint (k := k) (M₀.map res * C.map res)
      (Grassmannian.isUnit_eval_coordinate hu)
      (Grassmannian.chartCoordinate J J') := by
    refine ((Scheme.ΓSpecIso (CommRingCat.of R')).commRingCatIsoToRingEquiv.symm.injective ?_)
    show (Scheme.ΓSpecIso Γ(X.left, Tm)).inv v = (Scheme.ΓSpecIso (CommRingCat.of R')).inv _
    rw [← appLE_chartPoint _ J hu hpD, ← appLE_fromSpec haff haff.fromSpec_preimage_self.ge]
    have h1 : (haff.fromSpec ≫ f.left ≫ π).appLE (e ''ᵁ D) ⊤
        (by rw [hG, Scheme.Hom.comp_preimage, e.preimage_image_eq]; exact hpD) =
        (e.appIso D).hom ≫ p.appLE D ⊤ hpD := by
      simp only [hG]
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    rw [← Scheme.Hom.appLE_comp_appLE _ _ _ Tm ⊤ hsrc haff.fromSpec_preimage_self.ge] at h1
    refine (congrArg (fun q => q.hom ((e.appIso D).inv r)) h1).trans ?_
    show p.appLE D ⊤ hpD ((e.appIso D).hom ((e.appIso D).inv r)) = _
    rw [Iso.inv_hom_id_apply]
    rfl
  have hmul : v * res m = res (M.submatrix id J').det := by
    rw [hv, ← hdet, ← hdet]
    exact liftPoint_chartCoordinate_mul _ J J' hu
  have hcoc : restrictFun (le_inf hJ hJ')
      (preimageCocycle f.left (ρ.determinantCocycle j N) ⟨⟨d⟩, J⟩ ⟨⟨d⟩, J'⟩) =
        restrictFun hTm v := by
    simp only [preimageCocycle, MatrixRealisation.determinantCocycle, dite_true]
    refine (appLE_restrictFun f.left
      (inf_le_left : ρ.ambientChart j N ⟨⟨d⟩, J⟩ ⊓ ρ.ambientChart j N ⟨⟨d⟩, J'⟩ ≤ _)
      (le_inf hJ hJ') _).trans ?_
    show f.left.appLE _ T _ (π.app _ ((e.appIso D).inv r)) = restrictFun hTm v
    exact (congrArg (fun q => q.hom ((e.appIso D).inv r))
      (Scheme.Hom.appLE_map (f.left ≫ π) hsrc (homOfLE hTm).op)).symm
  rw [hcoc, ← restrictFun_restrictFun hTmU hTm, ← restrictFun_restrictFun hTmU hTm, ← map_mul]
  exact congrArg _ hmul

/-- **The frame of the minors.** -/
theorem exists_frame_minors :
    ∃ e : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
        (preimageCocycle f.left (ρ.determinantCocycle j N)) U,
      IsFrame (X := X) (cocycleLine _ (preimageCocycle f.left (ρ.determinantCocycle j N)))
          (show Γ(cocycleLine _ (preimageCocycle f.left (ρ.determinantCocycle j N)), U) from e) ∧
        ∀ J, e.1 ⟨⟨d⟩, J⟩ = restrictFun inf_le_left ((M₀ * C).submatrix id J).det := by
  classical
  have hsub : ∀ T : X.left.Opens, T ≤ ⊥ → Subsingleton Γ(X.left, T) := fun T hT => by
    rw [le_bot_iff] at hT
    subst hT
    exact CommRingCat.subsingleton_of_isTerminal X.left.sheaf.isTerminalOfEmpty
  let comp : ∀ a : ρ.ChartIndex j N, Γ(X.left, U) := fun a =>
    if h : a.1 = ⟨d⟩ then ((M₀ * C).submatrix id fun x => a.2 (x.cast (by rw [h]))).det else 0
  refine ⟨⟨fun a => restrictFun inf_le_left (comp a), fun a b T hTU ha hb => ?_⟩, ?_,
    fun J => by simp only [comp, dite_true]; rfl⟩
  · rw [restrictFun_restrictFun, restrictFun_restrictFun]
    by_cases ha' : a.1 = ⟨d⟩
    swap
    · have := hsub T ((le_inf hTU ha).trans (inf_preimage_ambientChart_le_bot hU hq a ha'))
      exact Subsingleton.elim _ _
    by_cases hb' : b.1 = ⟨d⟩
    swap
    · have := hsub T ((le_inf hTU hb).trans (inf_preimage_ambientChart_le_bot hU hq b hb'))
      exact Subsingleton.elim _ _
    obtain ⟨_, J⟩ := a
    obtain ⟨_, J'⟩ := b
    obtain rfl : _ = ULift.up d := ha'
    obtain rfl : _ = ULift.up d := hb'
    simp only [comp, dite_true]
    exact (restrictFun_preimageCocycle_mul hU hq J J' T hTU ha hb).symm
  · refine isFrame_of_isUnit_components (iSup_preimage f.left (ρ.iSup_ambientChart j N))
      (preimageCocycle_self f.left (ρ.determinantCocycle_self j N))
      (preimageCocycle_mul f.left (ρ.determinantCocycle_mul j N)) _ fun a => ?_
    by_cases ha : a.1 = ⟨d⟩
    swap
    · have := hsub _ (inf_preimage_ambientChart_le_bot hU hq a ha)
      exact isUnit_of_subsingleton _
    obtain ⟨_, J⟩ := a
    obtain rfl : _ = ULift.up d := ha
    simp only [comp, dite_true]
    have hle := (inf_preimage_ambientChart hU hq J).le
    rw [← restrictFun_restrictFun (X.left.basicOpen_le _) hle]
    exact (RingedSpace.isUnit_res_basicOpen X.left.toLocallyRingedSpace.toRingedSpace _).map _

end SatakePackage.LanglandsSatake

end
