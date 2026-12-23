import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.UniqueModification

/-!
# The loop singled out by a Higgs field

A Higgs field that is not nilpotent singles out a loop in each closed orbit of a suitable weight, if
it is written in a frame that belongs to this loop.

## Main definitions and results

* `HopfAlgebra.BorelTorus.SinglesOut`: a Higgs field singles out a loop.
* `HopfAlgebra.BorelTorus.SinglesOut.exists_eq_mul_of_forall`: the loop is the only one with its
  values on deformations.
* `HopfAlgebra.BorelTorus.exists_singlesOut`: this happens if it is not nilpotent.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open LanglandsTheory (loopTranslation)
open scoped PowerSeries LaurentSeries TensorProduct

universe u

namespace HopfAlgebra

section Central

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι : Type*} {X : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  (b : D.P.Base) [IsAlgClosed k] [CharZero k] [IsAlgClosed K] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

omit [IsAlgClosed K] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed k] [Module.Finite ℤ X]
  [Finite ι] [D.P.IsReduced] in
/-- Powers for central coweights act trivially on the tangent vectors. -/
theorem tangentAdjoint_power_of_central {y : Y} (hy : ∀ i, D.P.root' i y = 0)
    (v : tangentSpace k H K⸨X⸩) : tangentAdjoint (D.power K y) v = v := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  refine V.tangentMat_injective ?_
  have h : Commute (V.mat (D.power K y)) (V.tangentMat v) := by
    rw [V.mat_power]
    refine (Matrix.commute_diagonal_iff.2 fun i j hij ↦ ?_).symm
    rw [V.tangentMat_apply, V.c_eq_zero_of_exps_ne hy fun h ↦ hij (by rw [h])]
    exact map_zero _
  rw [V.tangentMat_tangentAdjoint, h.eq, mul_assoc, V.mat_mul_inv, mul_one]

/-- **A Higgs field that is not nilpotent singles out a modification**, of a central coweight if it
pairs with one of them. -/
theorem exists_isUniqueModification (hG : IsReductive k H) (hD : Function.Surjective D.torus)
    {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ : IsHiggsForm θ)
    {s : K ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ ξ, coadjointValue s ξ = θ (pole k H K ξ)) (hnil : ¬ IsNilpotentCoadjoint s) :
    ∃ (c : ArcGroup k H K) (l : Y), b.IsDominantCoweight l ∧
      (let e := ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹
      (∀ v, θ (tangentAdjoint e (integral v)) = 0) ∧
      θ (tangentAdjoint e (velocity (LaurentSeries.derivationT k K) (D.power K l))) ≠ 0 ∧
      IsUniqueModification D b θ l e) := by
  by_cases hcent : ∀ y : Y, (∀ i, D.P.root' i y = 0) →
      θ (velocity (LaurentSeries.derivationT k K) (D.power K y)) = 0
  · obtain ⟨c, l, hl, -, h⟩ := exists_modification D b hG hD hθ hcent hs hnil
    exact ⟨c, l, hl, h⟩
  · push Not at hcent
    obtain ⟨y, hy, hne⟩ := hcent
    have h (v : tangentSpace k H K⸨X⸩) : tangentAdjoint (D.power K y)⁻¹ v = v := by
      conv_lhs => rw [← tangentAdjoint_power_of_central D hy v, ← LinearMap.comp_apply,
        ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one]
      rfl
    refine ⟨1, y, fun i _ ↦ (hy i).ge, ?_⟩
    simp only [map_one, one_mul, h]
    exact ⟨hθ.integral_eq_zero, hne, isUniqueModification_of_central D b hD θ hy⟩

include D in
omit [IsAlgClosed K] [D.P.IsReduced] in
/-- A Higgs field that is regular in a frame is so over larger fields. -/
theorem IsHiggsForm.eq_zero_of_baseChange (hG : IsReductive k H) {θ : tangentSpace k H K⸨X⸩ →+ K}
    (hθ : IsHiggsForm θ) {e : LoopGroup k H K} (h : ∀ v, θ (tangentAdjoint e (integral v)) = 0)
    {F : Type u} [Field F] [Algebra k F] (j : K →ₐ[k] F) {θ' : tangentSpace k H F⸨X⸩ →+ F}
    (hθ' : IsHiggsForm θ')
    (hj : ∀ v, θ' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v))
    (v : tangentSpace k H F⟦X⟧) :
    θ' (tangentAdjoint (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) e) (integral v)) = 0 := by
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  obtain ⟨v₀, hv₀⟩ := hG.exists_forall_eq_residue hV hθ
  obtain ⟨v₁, hv₁⟩ := hG.exists_integral_eq hV (u := tangentAdjoint e⁻¹ (integral v₀)) fun w ↦ by
    rw [← V.trace_tangentMat_tangentAdjoint, ← hv₀, h]
  have hint (u : tangentSpace k H K⟦X⟧) :
      integral (tangentBaseChange (PowerSeries.mapAlgHom j) u) =
      tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) (integral u) := by
    rw [integral, integral, tangentBaseChange_comp, tangentBaseChange_comp]
    exact congrArg (tangentBaseChange · u) (AlgebraicGeometry.ofPowerSeriesAlgHom_mapAlgHom k
      (R := .of k K) (R' := .of k F) (CommAlgCat.ofHom j)).symm
  rw [V.eq_residue_of_baseChange j hv₀ hθ' hj, V.trace_tangentMat_tangentAdjoint, ← map_inv, hint,
    ← tangentMap_tangentAdjoint, ← hv₁, ← hint, integral, integral, V.trace_tangentBaseChange]
  exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))

end Central

namespace BorelTorus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : BorelTorus k H Λ) {K : Type u}

section

variable [i : CommRing K] [Algebra k K]

/-- A Higgs field `θ` **singles out a loop** `g` among those in the closure of the orbit of `l`: it
is regular in the frame moved by `g` and pairs with the derivative of `g`, and `g` is the only loop
up to arcs, over all fields, with the first property and this value. -/
structure SinglesOut (l : Λ →+ ℤ) (θ : tangentSpace k H K⸨X⸩ →+ K) (g : LoopGroup k H K) :
    Prop where
  eq_zero (v) : θ (tangentAdjoint g⁻¹ (integral v)) = 0
  ne_zero : θ (tangentAdjoint g⁻¹ (velocity (LaurentSeries.derivationT k K) g)) ≠ 0
  exists_eq_mul {F : Type u} [Field F] [Algebra k F] (j : K →ₐ[k] F)
    {θ' : tangentSpace k H F⸨X⸩ →+ F} (_ : IsHiggsForm θ')
    (_ : ∀ v, θ' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v)) {m : Λ →+ ℤ}
    (_ : T.IsDominant m) (_ : T.DominanceLE m l) (h h' : ArcGroup k H F) :
      let γ := ArcGroup.toLoopGroup k H F h * loopTranslation T m F * ArcGroup.toLoopGroup k H F h'
      let g' := pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g
      (∀ v, θ' (tangentAdjoint (g'⁻¹ * γ) (integral v)) = 0) →
      θ' (tangentAdjoint g'⁻¹ (velocity (LaurentSeries.derivationT k F) γ)) =
        θ' (tangentAdjoint g'⁻¹ (velocity (LaurentSeries.derivationT k F) g')) →
      ∃ a, γ = g' * ArcGroup.toLoopGroup k H F a

variable {T}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **The loop that is singled out** is the only one with its values on the deformations of the
frame and of the point of the disc. -/
theorem SinglesOut.exists_eq_mul_of_forall {l : Λ →+ ℤ} {θ : tangentSpace k H K⸨X⸩ →+ K}
    {g : LoopGroup k H K} (hθ : T.SinglesOut l θ g) {F : Type u} [i' : CommRing F] [Algebra k F]
    (hF : IsField F) (j : K →ₐ[k] F) {θ₁ θ₂ : tangentSpace k H F⸨X⸩ →+ F} (h₁ : IsHiggsForm θ₁)
    (h₂ : IsHiggsForm θ₂)
    (hj : ∀ v, θ₁ (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v)) {m : Λ →+ ℤ}
    (hm : T.IsDominant m) (hml : T.DominanceLE m l) {γ : LoopGroup k H F} {a b : ArcGroup k H F}
    (hγ : γ = ArcGroup.toLoopGroup k H F a * loopTranslation T m F * ArcGroup.toLoopGroup k H F b)
    (ι : F →ₐ[k] F⸨X⸩) (h : ∀ v c, θ₁ (tangentAdjoint (pointsMap k H
      (LaurentSeries.mapCoeffAlgHom j) g)⁻¹ (v - ι c • velocity (LaurentSeries.derivationT k F)
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g))) =
      θ₂ (tangentAdjoint γ⁻¹ (v - ι c • velocity (LaurentSeries.derivationT k F) γ))) :
    ∃ z, γ = pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g * ArcGroup.toLoopGroup k H F z := by
  obtain ⟨i', rfl⟩ : ∃ i'' : Field F, i''.toCommRing = i' := ⟨hF.toField, rfl⟩
  subst hγ
  have hsub (v w : tangentSpace k H F⸨X⸩) (e : LoopGroup k H F) (θ' : tangentSpace k H F⸨X⸩ →+ F) :
      θ' (tangentAdjoint e (v - w)) = θ' (tangentAdjoint e v) - θ' (tangentAdjoint e w) :=
    (congrArg θ' (map_sub (tangentAdjoint e) v w)).trans (map_sub θ' _ _)
  simp only [hsub] at h
  refine hθ.exists_eq_mul j h₁ hj hm hml a b (fun v ↦ ?_) ?_
  · have h0 := h (tangentAdjoint (ArcGroup.toLoopGroup k H F a * loopTranslation T m F *
      ArcGroup.toLoopGroup k H F b) (integral v)) 0
    simp only [map_zero, zero_smul, sub_zero] at h0
    rw [tangentAdjoint_mul]
    refine h0.trans ?_
    rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one]
    exact h₂.integral_eq_zero v
  · have h1 := h (velocity (LaurentSeries.derivationT k F) (ArcGroup.toLoopGroup k H F a *
      loopTranslation T m F * ArcGroup.toLoopGroup k H F b)) 1
    simp only [map_one, one_smul, sub_self] at h1
    exact sub_eq_zero.1 h1

/-- The Higgs field is regular in the frame moved by the loop, over all fields. -/
theorem SinglesOut.eq_zero_of_baseChange [Algebra.FiniteType k H] (hH : IsReductive k H)
    {l : Λ →+ ℤ} {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ' : IsHiggsForm θ) {g : LoopGroup k H K}
    (hθ : T.SinglesOut l θ g) (hK : IsField K) {F : Type u} [i' : CommRing F] [Algebra k F]
    (hF : IsField F) (j : K →ₐ[k] F) {θ₁ : tangentSpace k H F⸨X⸩ →+ F} (h₁ : IsHiggsForm θ₁)
    (hj : ∀ v, θ₁ (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v))
    (v : tangentSpace k H F⟦X⟧) :
    θ₁ (tangentAdjoint (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g)⁻¹ (integral v)) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i'' : Field K, i''.toCommRing = i := ⟨hK.toField, rfl⟩
  obtain ⟨i', rfl⟩ : ∃ i'' : Field F, i''.toCommRing = i' := ⟨hF.toField, rfl⟩
  obtain ⟨ι, _, D, -⟩ := T.exists_cellDatum hH
  rw [← map_inv]
  exact hθ'.eq_zero_of_baseChange D hH hθ.eq_zero j h₁ hj v

end

variable [Field K] [Algebra k K]

/-- **A Higgs field that is not nilpotent singles out loops**: those in the orbit of a dominant
cocharacter, if the frame is moved suitably. -/
theorem exists_singlesOut [IsAlgClosed K] [Algebra.FiniteType k H] (hH : IsReductive k H)
    {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ : IsHiggsForm θ)
    {s : K ⊗[k] Module.Dual k (PointDerivation k H)}
    (hs : ∀ ξ, coadjointValue s ξ = θ (pole k H K ξ)) (hnil : ¬ IsNilpotentCoadjoint s) :
    ∃ (l : Λ →+ ℤ) (c : ArcGroup k H K), T.IsDominant l ∧ ∀ (h a u b : ArcGroup k H K)
      (g : LoopGroup k H K), g = ArcGroup.toLoopGroup k H K h * loopTranslation T l K *
        ArcGroup.toLoopGroup k H K a →
      ArcGroup.toLoopGroup k H K b = g⁻¹ * ArcGroup.toLoopGroup k H K u * g →
      T.SinglesOut l (θ.comp (tangentAdjoint
        (ArcGroup.toLoopGroup k H K (c * a * b))).toAddMonoidHom) g := by
  obtain ⟨ι, _, D, b', F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := T.exists_cellDatum hH
  obtain ⟨c, l, hl, h0, hne, hu⟩ := exists_isUniqueModification D b' hH hsurj hθ hs hnil
  have hpow (m : Λ →+ ℤ) (F : Type u) [Field F] [Algebra k F] :
      loopTranslation T m F = D.power F m := by
    exact (LanglandsTheory.cocharacterUnitPoint_eq_torusPoint T D hev htor m _).trans
      (congrArg (fun v ↦ D.tor (cocharacterPoint (D.P.toLinearMap.flip m) v)) (Units.ext rfl))
  refine ⟨l, c, (isDominant_iff hev hpos).2 hl, fun h a u b g hg hb ↦ ?_⟩
  rw [hpow] at hg
  have hmul {F : Type u} [Field F] [Algebra k F] (x y : LoopGroup k H F) (v) :
      tangentAdjoint x (tangentAdjoint y v) = tangentAdjoint (x * y) v := by
    rw [tangentAdjoint_mul]
    rfl
  have hq : ArcGroup.toLoopGroup k H K (h⁻¹ * u * h) * D.power K l =
      D.power K l * ArcGroup.toLoopGroup k H K (a * b * a⁻¹) := by
    simp only [map_mul, map_inv, hb, hg]
    group
  have hr : ArcGroup.toLoopGroup k H K (c * a * b) * g⁻¹ =
      ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹ * ArcGroup.toLoopGroup k H K (h⁻¹ * u) := by
    simp only [map_mul, map_inv, hb]
    rw [hg]
    group
  have hθ₀ (x : LoopGroup k H K) (v) : θ.comp (tangentAdjoint
      (ArcGroup.toLoopGroup k H K (c * a * b))).toAddMonoidHom (tangentAdjoint x v) =
        θ (tangentAdjoint (ArcGroup.toLoopGroup k H K (c * a * b) * x) v) := by
    rw [← hmul]
    rfl
  have h1 : ArcGroup.toLoopGroup k H K (h⁻¹ * u) * g =
      D.power K l * ArcGroup.toLoopGroup k H K (a * b) := by
    have h2 : ArcGroup.toLoopGroup k H K u * g = g * ArcGroup.toLoopGroup k H K b := by
      rw [hb]
      group
    rw [map_mul, mul_assoc, h2, map_inv, hg, map_mul]
    group
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [hθ₀, hr, ← hmul, tangentAdjoint_toLoopGroup, h0]
  · obtain ⟨v, hv⟩ := exists_integral_eq_velocity (h⁻¹ * u)
    obtain ⟨w, hw⟩ := exists_integral_eq_velocity (a * b)
    have h2 := congrArg (fun v ↦ θ (tangentAdjoint
      (ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹) v))
      (congrArg (velocity (LaurentSeries.derivationT k K)) h1)
    simp only [velocity_mul, map_add, ← hv, ← hw, h0, zero_add, hmul, inv_mul_cancel_right,
      tangentAdjoint_toLoopGroup, hθ.integral_eq_zero, add_zero] at h2
    rw [hθ₀, hr, h2]
    exact hne
  · intro F _ _ j θ' hθ' hj m hm hlm x y γ g' hA hB
    let μ (z : ArcGroup k H K) : ArcGroup k H F := pointsMap k H (PowerSeries.mapAlgHom j) z
    have hμ (z) : ArcGroup.toLoopGroup k H F (μ z) =
        pointsMap k H (LaurentSeries.mapCoeffAlgHom j) (ArcGroup.toLoopGroup k H K z) :=
      (AlgebraicGeometry.loopGroupFunctor_map_toLoopGroup k H (R := .of k K) (S := .of k F)
        (CommAlgCat.ofHom j) z).symm
    let θ₁ : tangentSpace k H F⸨X⸩ →+ F := θ'.comp (tangentAdjoint
      (ArcGroup.toLoopGroup k H F (μ (c * a * b))⁻¹)).toAddMonoidHom
    have hθ₁ (z : LoopGroup k H F) (v) : θ' (tangentAdjoint z v) =
        θ₁ (tangentAdjoint (ArcGroup.toLoopGroup k H F (μ (c * a * b)) * z) v) := by
      refine Eq.trans ?_ (congrArg θ' (hmul _ _ v)).symm
      rw [map_inv, inv_mul_cancel_left]
    have h₁ : IsHiggsForm θ₁ := ⟨fun r v ↦ (congrArg θ' ((tangentAdjoint
      (ArcGroup.toLoopGroup k H F (μ (c * a * b))⁻¹)).map_smul _ v)).trans (hθ'.C_smul r _),
      fun v ↦ (congrArg θ' (tangentAdjoint_toLoopGroup _ v)).trans (hθ'.integral_eq_zero _)⟩
    have hj₁ (v) : θ₁ (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v) := by
      have h2 := hj (tangentAdjoint (ArcGroup.toLoopGroup k H K (c * a * b))⁻¹ v)
      rw [hθ₀, mul_inv_cancel, tangentAdjoint_one, tangentMap_tangentAdjoint, map_inv, ← hμ,
        ← map_inv] at h2
      exact h2
    have he : pointsMap k H (LaurentSeries.mapCoeffAlgHom j)
        (ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹) =
          ArcGroup.toLoopGroup k H F (μ c) * (D.power F l)⁻¹ := by
      rw [map_mul, map_inv, D.map_power, hμ]
    have hr' : ArcGroup.toLoopGroup k H F (μ (c * a * b)) * g'⁻¹ =
        ArcGroup.toLoopGroup k H F (μ c) * (D.power F l)⁻¹ *
          ArcGroup.toLoopGroup k H F (μ (h⁻¹ * u)) := by
      rw [← he, hμ, hμ, ← map_mul, ← hr, map_mul (pointsMap k H (LaurentSeries.mapCoeffAlgHom j)),
        map_inv (pointsMap k H (LaurentSeries.mapCoeffAlgHom j))]
    have hg' : g' = ArcGroup.toLoopGroup k H F (μ h) * D.power F l *
        ArcGroup.toLoopGroup k H F (μ a) := by
      rw [hμ, hμ, ← D.map_power K l j, ← map_mul, ← map_mul, ← hg]
    have hq' : ArcGroup.toLoopGroup k H F (μ (h⁻¹ * u) * μ h) * D.power F l =
        D.power F l * ArcGroup.toLoopGroup k H F (μ (a * b * a⁻¹)) := by
      rw [← map_mul (pointsMap k H (PowerSeries.mapAlgHom j)), hμ, hμ, ← D.map_power K l j,
        ← map_mul, ← map_mul, hq]
    obtain ⟨z, hz⟩ := hu.exists_eq_mul j h₁ hj₁ (hμ c) rfl (fun v ↦ by
      rw [← he]
      exact hθ.eq_zero_of_baseChange D hH h0 j h₁ hj₁ v) hq'
      ((isDominant_iff hev hpos).1 hm) ((dominanceLE_iff hev hbrd hpos).1 hlm)
      (γ := γ) (h₁ := x) (h₂ := y) (by rw [← hpow]) (fun v ↦ by
        rw [← hr', mul_assoc, ← hθ₁, hA]) (by
        obtain ⟨w, hw⟩ := exists_integral_eq_velocity (μ a)
        rw [← hr', ← hθ₁, hB, hθ₁, hr', hg', velocity_mul, map_add, map_add, add_eq_left, ← hw,
          hmul, mul_assoc, mul_assoc, ← mul_assoc (ArcGroup.toLoopGroup k H F (μ (h⁻¹ * u))),
          ← map_mul, hq', inv_mul_cancel_left, ← map_mul, tangentAdjoint_toLoopGroup,
          h₁.integral_eq_zero])
    refine ⟨(μ a)⁻¹ * z, ?_⟩
    rw [hz, hg', map_mul, map_inv]
    group

end BorelTorus

end HopfAlgebra

end
