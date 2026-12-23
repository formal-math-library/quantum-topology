import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops
import Canon.Lemmas.SatakeTheory.ArcOrbits.ScaledImmersion
import Canon.Lemmas.SatakeTheory.ArcOrbits.TorusCharts
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows

/-!
# Orbits of arcs are immersed affine spaces

Let `l` be a dominant cocharacter.  The orbit of `t^l` under the arcs in the unipotent radical is an
affine space, immersed in the lattices of a level: the coordinates of the chart of `t^l` are
homogeneous for the action of a cocharacter of the torus that contracts the orbit, and maps that
agree at them are equal, so they generate the functions on the affine space.

## Main results

* `HopfAlgebra.BorelTorus.isImmersion_windowPoint_arcLoop`
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra
open Grassmannian (ProductVariables)
open LanglandsStatement.MatrixRealisation (weightSlotFrame)
open SatakeTheory.OneLabel (HasLevel windowPoint)

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜] {l deg : X →+ ℤ}
  (hA : IsPositiveGrading deg 𝒜) {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {u : Points k H (PowerSeries A)} {u' : Points k H (PowerSeries B)}

include hA

/-- Maps between two families that represent the cosets are inverse. -/
theorem IsUniversalArc.comp_eq_id (hu : IsUniversalArc 𝒜 l u) {φ : A →ₐ[k] B} {ψ : B →ₐ[k] A}
    (hφ : IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom φ) u)⁻¹ * u'))
    (hψ : IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom ψ) u')⁻¹ * u)) :
    ψ.comp φ = .id k A := by
  have h := (hφ.map ψ).mul hA hψ
  have e : pointsMap k H (PowerSeries.mapAlgHom ψ) (pointsMap k H (PowerSeries.mapAlgHom φ) u) =
      pointsMap k H (PowerSeries.mapAlgHom (ψ.comp φ)) u :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => PowerSeries.ext fun n => rfl))
  have e' : pointsMap k H (PowerSeries.mapAlgHom (.id k A)) u = u :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => PowerSeries.ext fun n => rfl))
  rw [map_mul, map_inv, e, mul_assoc, mul_inv_cancel_left] at h
  refine (hu A u).unique h ?_
  rw [e', inv_mul_cancel]
  exact isDeep_one hA

/-- **Two families that represent the cosets** are isomorphic. -/
theorem IsUniversalArc.exists_algEquiv (hu : IsUniversalArc 𝒜 l u) (hu' : IsUniversalArc 𝒜 l u') :
    ∃ e : A ≃ₐ[k] B, IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom e.toAlgHom) u)⁻¹ * u') := by
  obtain ⟨φ, hφ⟩ := (hu B u').exists
  obtain ⟨ψ, hψ⟩ := (hu' A u).exists
  exact ⟨.ofAlgHom φ ψ (hu'.comp_eq_id hA hψ hφ) (hu.comp_eq_id hA hφ hψ), hφ⟩

end PositiveGradedBialgebra

/-- The point of a family of loops at a rational point. -/
theorem SatakeTheory.OneLabel.windowPoint_pointToPoint {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N n : ℕ}
    {g : LoopGroup k H (MvPolynomial (Fin n) k)} (h : HasLevel ρ N g) (a : Fin n → k) :
    windowPoint h (MvPolynomial.pointToPoint a) = ρ.loopClosedPoint N
      (HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom (MvPolynomial.aeval a)) g) := by
  rw [MatrixRealisation.loopClosedPoint, ← windowPoint_eq_loopPoint (h.map (MvPolynomial.aeval a)),
    ← map_windowPoint h]
  refine congrArg (windowPoint h) (PrimeSpectrum.ext (Ideal.ext fun f => ?_))
  change f ∈ MvPolynomial.vanishingIdeal k {a} ↔
    MvPolynomial.aeval a f ∈ IsLocalRing.maximalIdeal k
  simp [IsLocalRing.maximalIdeal_eq_bot, MvPolynomial.mem_vanishingIdeal_iff]

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- The character of a power of a unit. -/
def powerCharacter (γ : X →+ ℤ) (r : kˣ) : Multiplicative X →* k :=
  (Units.coeHom k).comp ((zpowersHom kˣ r).comp γ.toMultiplicative)

theorem powerCharacter_ofAdd (γ : X →+ ℤ) (r : kˣ) (x : X) :
    powerCharacter γ r (Multiplicative.ofAdd x) = ((r ^ γ x : kˣ) : k) := rfl

variable [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] {R : CommAlgCat.{u} k}

/-- The translates of `t^l` over other algebras. -/
theorem pointsMap_arcLoop {S : CommAlgCat.{u} k} (f : R ⟶ S) (l : X →+ ℤ)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) (P.arcLoop l n) =
      P.arcLoop l (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f.hom) n) := by
  rw [arcLoop, map_mul, arcLoop, ← pointsMap_comp k H (LaurentSeries.mapCoeffAlgHom f.hom),
    ← LaurentSeries.mapCoeffAlgHom_comp, Subsingleton.elim (f.hom.comp (Algebra.ofId k R))]
  refine congrArg (· * _) ?_
  exact congrArg (fun φ => pointsMap k H φ (subgroupPoints P.radical n))
    (ofPowerSeriesAlgHom_mapAlgHom k f)

/-- The torus acts on the translates of `t^l`. -/
theorem arcLoop_act (l : X →+ ℤ) (t : Multiplicative X →* PowerSeries R)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    P.arcLoop l ((CharacterAction.conjugation P.isNormalised_radical).act t n) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          ((HahnSeries.ofPowerSeries ℤ R).toMonoidHom.comp t) * P.arcLoop l n *
        (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          ((HahnSeries.ofPowerSeries ℤ R).toMonoidHom.comp t))⁻¹ := by
  have h := torusPoint_mul P.torus ((HahnSeries.ofPowerSeries ℤ R).toMonoidHom.comp t)
    (loopCharacter R l)
  rw [mul_comm, torusPoint_mul] at h
  have h' : ArcGroup.toLoopGroup k H R (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] _) t) =
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        ((HahnSeries.ofPowerSeries ℤ R).toMonoidHom.comp t) :=
    pointsMap_torusPoint (LaurentSeries.ofPowerSeriesAlgHom k R) _ t
  rw [arcLoop, arcLoop, map_loopPoint, CharacterAction.subgroupPoints_act, map_mul, map_mul,
    map_inv, h']
  simp only [mul_assoc, mul_right_inj]
  exact (Commute.inv_right h).eq.symm

/-- The translates of `t^l` over the ground field. -/
theorem arcLoop_ground (l : X →+ ℤ) (n : Points k (H ⧸ P.radical) (PowerSeries k)) :
    P.arcLoop (R := .of k k) l n =
      ArcGroup.toLoopGroup k H k (subgroupPoints P.radical n) * P.loopPoint l :=
  congrArg (_ * ·) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    HahnSeries.ext (funext fun _ => rfl))))

section Chart

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ}
  {l γ : X →+ ℤ} (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α) {d : ρ.AmbientDim N}
  {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJl : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot l (F j).weight N p)

include hH hγ hJl in
/-- **The coordinates of translates of `t^l` in its chart** are multiplied by characters when the
torus acts, and those of weights that are not positive vanish. -/
theorem exists_chartPoint {n : Points k (H ⧸ P.radical) (PowerSeries k)}
    (hn : ρ.IsBounded N (P.arcLoop (R := .of k k) l n)) : ∃ y : ProductVariables J → k,
      (∀ i, y i ≠ 0 → 0 < γ ((F i.1).weight i.2.2.1.down.1 - (F i.1).weight (J i.1 i.2.1).down.1)) ∧
      ∀ s : Multiplicative X →* k,
        let n' := (CharacterAction.conjugation P.isNormalised_radical).act
          (PowerSeries.C.toMonoidHom.comp s) n
        ρ.IsBounded N (P.arcLoop (R := .of k k) l n') →
          ρ.loopClosedPoint N (P.arcLoop (R := .of k k) l n') =
            ρ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint fun i =>
              s (Multiplicative.ofAdd ((F i.1).weight i.2.2.1.down.1 -
                (F i.1).weight (J i.1 i.2.1).down.1)) * y i) := by
  have hraise := fun j => (F j).isRaising_pointMatrix hH (ρ.isComatrix j) hγ
    (u := ArcGroup.toLoopGroup k H k (subgroupPoints P.radical n)) fun a ha =>
      (congrArg (HahnSeries.ofPowerSeries ℤ k) (subgroupPoints_vanish P.radical n ha)).trans
        (map_zero _)
  have hn' := hn
  rw [arcLoop_ground] at hn'
  choose B h1 h0 hs hspan using fun j => MatrixRealisation.exists_cellMatrix F hraise hn' j
  refine ⟨fun i => B i.1 ⟨J i.1 i.2.1, (hJl _ _).1 ⟨_, rfl⟩⟩ i.2.2.1, fun i hi => ?_,
    fun s hb => ?_⟩
  · have h := hs i.1 _ _ (fun h => i.2.2.2 ((hJl _ _).2 h)) hi
    rwa [map_sub, sub_pos]
  · refine (MatrixRealisation.loopClosedPoint_eq_chart_of_diagonal F hJ hJl hn' hb
      (s := fun j a => s (Multiplicative.ofAdd ((F j).weight a)))
      (s' := fun j a => s (Multiplicative.ofAdd (-(F j).weight a))) (fun j a => ?_) (fun j => ?_)
        h1 h0 hspan).trans ?_
    · rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
    · let t := (HahnSeries.ofPowerSeries ℤ k).toMonoidHom.comp (PowerSeries.C.toMonoidHom.comp s)
      let i : Multiplicative X →* Multiplicative X := invMonoidHom
      have ht : (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
          HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (t.comp i) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← torusPoint_mul, show t * t.comp i = 1 from MonoidHom.ext fun x =>
          (map_mul t x x⁻¹).symm.trans ((congrArg t (mul_inv_cancel x)).trans (map_one t)),
          torusPoint_one]
      rw [← arcLoop_ground, arcLoop_act, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
        (F j).pointMatrix_mul (ρ.isComatrix j), (F j).pointMatrix_mul (ρ.isComatrix j), ht,
        (F j).pointMatrix_torusPoint, (F j).pointMatrix_torusPoint]
      refine congrArg₂ (· * _ * ·) (congrArg Matrix.diagonal (funext fun a => ?_))
        (congrArg Matrix.diagonal (funext fun a => ?_))
      · exact HahnSeries.ofPowerSeries_C _
      · exact HahnSeries.ofPowerSeries_C _
    · simp only [← map_mul, ← ofAdd_add, neg_add_eq_sub]

end Chart

section Affine

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {l γ : X →+ ℤ} (hl : P.IsDominant l) {ρ : MatrixRealisation k H} {N n : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (MvPolynomial (Fin n) k))}

include hH hl in
/-- Orbits of arcs with coordinates that the torus contracts. -/
theorem isImmersion_windowPoint_of_contraction (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α)
    (hA : IsPositiveGrading γ P.radicalGrading)
    (hu : IsUniversalArc P.radicalGrading l u)
    (h : HasLevel ρ N (P.arcLoop (R := .of k (MvPolynomial (Fin n) k)) l u))
    {w : Fin n → ℕ} (hw : ∀ v, w v ≠ 0) (hs : ∀ (r : kˣ) (a : Fin n → k),
      (CharacterAction.conjugation P.isNormalised_radical).act
          (PowerSeries.C.toMonoidHom.comp (powerCharacter γ r))
          (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom (MvPolynomial.aeval a)) u) =
        pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom (MvPolynomial.aeval fun v =>
          (r : k) ^ w v * a v)) u) : IsImmersion (windowPoint h) := by
  have F := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨d, J, hJ, hJl⟩ := MatrixRealisation.exists_latticeColumns F N l
  have hpt (a : Fin n → k) : windowPoint h (MvPolynomial.pointToPoint a) = ρ.loopClosedPoint N
      (P.arcLoop (R := .of k k) l (pointsMap k (H ⧸ P.radical)
        (PowerSeries.mapAlgHom (MvPolynomial.aeval a)) u)) :=
    (SatakeTheory.OneLabel.windowPoint_pointToPoint h a).trans (congrArg (ρ.loopClosedPoint N)
      (P.pointsMap_arcLoop (CommAlgCat.ofHom (MvPolynomial.aeval a)) l u))
  have hb (a : Fin n → k) : ρ.IsBounded N (P.arcLoop (R := .of k k) l (pointsMap k (H ⧸ P.radical)
      (PowerSeries.mapAlgHom (MvPolynomial.aeval a)) u)) := by
    have h' := SatakeTheory.OneLabel.hasLevel_iff_isBounded.1 (h.map (MvPolynomial.aeval a))
    exact (P.pointsMap_arcLoop (CommAlgCat.ofHom (MvPolynomial.aeval a)) l u) ▸ h'
  refine isImmersion_of_scaling (c := ρ.frameChart N k hJ (weightSlotFrame F N))
    (ρ.frameChart_hom N k hJ (weightSlotFrame F N)) (SatakeTheory.OneLabel.windowPoint_hom h) hw
    (m := fun i => (γ ((F i.1).weight i.2.2.1.down.1 - (F i.1).weight (J i.1 i.2.1).down.1)).toNat)
    (fun a => ?_) fun R _ _ φ ψ e => ?_
  · obtain ⟨y, hy, hy'⟩ := exists_chartPoint hH F hγ hJ hJl (hb a)
    refine ⟨y, fun r hr => ?_⟩
    have h₁ := hy' (powerCharacter γ (Units.mk0 r hr))
    dsimp only at h₁
    rw [hs] at h₁
    refine (hpt _).trans ((h₁ (hb _)).trans ?_)
    refine congrArg (fun z => ρ.frameChart N k hJ (weightSlotFrame F N)
      (MvPolynomial.pointToPoint z)) (funext fun i => ?_)
    obtain h0 | h0 := eq_or_ne (y i) 0
    · rw [h0, mul_zero, mul_zero]
    · rw [powerCharacter_ofAdd, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast,
        Int.toNat_of_nonneg (hy i h0).le]
  · rw [SatakeTheory.OneLabel.map_windowPoint h, SatakeTheory.OneLabel.map_windowPoint h,
      SatakeTheory.OneLabel.windowPoint_eq_iff] at e
    have e' := (SatakeTheory.OneLabel.loopTorsorClass_eq_iff (R := .of k R)).2 e
    have h₁ (φ : MvPolynomial (Fin n) k →ₐ[k] R) :=
      P.pointsMap_arcLoop (CommAlgCat.ofHom φ) l u
    have e'' := (loopTorsorClass_arcLoop_eq_iff (R := .of k R) hH hl).1
      ((congrArg _ (h₁ φ).symm).trans (e'.trans (congrArg _ (h₁ ψ))))
    have h₂ : IsDeep P.radicalGrading l
        ((pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom ψ) u)⁻¹ *
          pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom ψ) u) := by
      classical
      rw [inv_mul_cancel]
      exact isDeep_one hA
    exact (hu R _).unique e'' h₂

include hH hl in
/-- **Orbits of arcs are immersed affine spaces.** -/
theorem isImmersion_windowPoint_arcLoop (hu : IsUniversalArc P.radicalGrading l u)
    (h : HasLevel ρ N (P.arcLoop (R := .of k (MvPolynomial (Fin n) k)) l u)) :
    IsImmersion (windowPoint h) := by
  classical
  obtain ⟨deg, hA, hdeg, -, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨I, ⟨G⟩⟩ := exists_generators P.radicalGrading
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  have : Finite I := G.finite hA
  let _ : Fintype I := .ofFinite I
  let e := Fintype.equivFin (Σ i, Fin (l (G.degree i)).toNat)
  have hu₀ := G.isUniversalArc (l := l) hA e
  set u₀ := (G.pointsEquiv hA).symm fun i => ∑ s : Fin (l (G.degree i)).toNat,
    PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩) : MvPolynomial (Fin _) k) with hu₀'
  have hpos (i) : 0 < deg (G.degree i) := by
    obtain ⟨φ, -, -, h, -⟩ := G.exists_form i
    exact hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) fun h0 => by simp [h0] at h
  obtain ⟨E, hE⟩ := hu.exists_algEquiv hA hu₀
  obtain ⟨a, ha⟩ := SatakeTheory.OneLabel.loopTorsorClass_eq_iff.1
    ((loopTorsorClass_arcLoop_eq_iff (R := .of k (MvPolynomial (Fin _) k)) hH hl).2 hE)
  have ha' : pointsMap k H (LaurentSeries.mapCoeffAlgHom E.toAlgHom) (P.arcLoop
      (R := .of k (MvPolynomial (Fin n) k)) l u) * ArcGroup.toLoopGroup k H _ a =
        P.arcLoop (R := .of k (MvPolynomial (Fin _) k)) l u₀ :=
    (congrArg (· * _) (P.pointsMap_arcLoop (CommAlgCat.ofHom E.toAlgHom) l u)).trans ha
  have h₀ : HasLevel ρ N (P.arcLoop (R := .of k (MvPolynomial (Fin _) k)) l u₀) :=
    ha' ▸ (h.map E.toAlgHom).mul_toLoopGroup a
  have key : IsImmersion (windowPoint h₀) := by
    refine isImmersion_windowPoint_of_contraction hH hl hdeg hA hu₀ h₀
      (w := fun v => (deg (G.degree (e.symm v).1)).toNat) (fun v => ?_) fun r a => ?_
    · have := hpos (e.symm v).1
      omega
    · rw [CharacterAction.act_eq_scale _ G hA]
      refine G.ext_coord hA fun i => ?_
      rw [G.coord_scale, G.coord_pointsMap, G.coord_pointsMap, hu₀', G.coord_pointsEquiv_symm,
        map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => PowerSeries.ext fun m => ?_
      have h₁ : (PowerSeries.C.toMonoidHom.comp (powerCharacter deg r))
          (Multiplicative.ofAdd (G.degree i)) = PowerSeries.C ((r ^ deg (G.degree i) : kˣ) : k) :=
        rfl
      rw [h₁, PowerSeries.coeff_C_mul, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_monomial]
      split_ifs with hm
      · change _ * MvPolynomial.aeval a (MvPolynomial.X _) =
          MvPolynomial.aeval _ (MvPolynomial.X _)
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, e.symm_apply_apply,
          Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (hpos i).le]
      · rw [map_zero, map_zero, mul_zero]
  have : IsIso (Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map E.toRingEquiv.toCommRingCatIso.hom))
  rw [← (SatakeTheory.OneLabel.windowPoint_eq_iff (h.map E.toAlgHom) h₀).2 ⟨a, ha'⟩,
    ← SatakeTheory.OneLabel.map_windowPoint h] at key
  rw [← IsIso.inv_hom_id_assoc (Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom)) (windowPoint h)]
  infer_instance

end Affine

end HopfAlgebra.BorelTorus

end
