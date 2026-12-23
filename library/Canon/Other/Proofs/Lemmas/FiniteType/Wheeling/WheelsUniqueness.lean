import Canon.Other.Proofs.Lemmas.FiniteType.Symmetrization.Bijective
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.WheelsIdentity

/-!
# The equation that determines the wheels element

Of the sequences on the interval that are one in degree zero and consist of diagrams with vertices
on the interval in the higher degrees, only the symmetrisation of the wheels element has its
product by the exponential of a quarter chord carried by doubling to its product by the exponential
of a chord.

## Main results

* `Canon.FiniteType.closingEquiv_eq_chi_wheelsElement`
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace OpenJacobiSpace Finset

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace OpenJacobiSpace

/-- A combination that doubling the legs fixes has no legs. -/
theorem eq_killColour_of_legScale_two_eq {v : OpenJacobiSpace R Unit}
    (h : legScale (fun _ : Unit => (2 : R)) v = v) : v = killColour () v := by
  let G : OpenJacobiSpace R Unit →ₗ[R] OpenJacobiSpace R Unit :=
    JacobiModule.legwise fun l =>
      algebraMap ℚ R (if l = 0 then 0 else ((2 : ℚ) ^ l - 1)⁻¹) • LinearMap.id
  have hG : G ∘ₗ (legScale (fun _ : Unit => (2 : R)) - LinearMap.id) =
      LinearMap.id - killColour () := JacobiModule.linearMap_ext fun D hD => by
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, legScale_mk,
      LinearMap.id_apply, map_sub, map_smul, JacobiModule.legwise_mk, LinearMap.smul_apply,
      LinearMap.id_apply, legWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos D.numLegs with h0 | h0
    · rw [killColour_mk_of_free hD fun j => (Fin.cast h0 j).elim0]
      simp [h0]
    · rw [killColour_mk_of_leg hD (j := ⟨0, h0⟩) rfl, if_neg h0.ne', sub_zero, smul_smul,
        show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_pow, ← map_mul,
        ← sub_smul, ← map_sub]
      have h1 : (2 : ℚ) ^ D.numLegs - 1 ≠ 0 := sub_ne_zero.2
        (one_lt_pow₀ (by norm_num) h0.ne').ne'
      rw [show (2 : ℚ) ^ D.numLegs * ((2 : ℚ) ^ D.numLegs - 1)⁻¹ -
        ((2 : ℚ) ^ D.numLegs - 1)⁻¹ = 1 by field_simp, map_one, one_smul]
  have e := LinearMap.congr_fun hG v
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, h, sub_self, map_zero,
    LinearMap.sub_apply, LinearMap.id_apply] at e
  exact sub_eq_zero.1 e.symm

end OpenJacobiSpace

variable [Invertible (2 : R)]

/-- The part without vertices on the interval, read as open diagrams without legs, of the
symmetrisation cut open is the part without legs. -/
theorem mapColour_pointFreePart_closingEquiv_symm_chi (v : OpenJacobiSpace R Unit) :
    mapColour R (fun e : Empty => (e.elim : Unit))
      (pointFreePart R ((closingEquiv R).symm (chi R v))) = killColour () v := by
  refine LinearMap.congr_fun
    (f := mapColour R (fun e : Empty => (e.elim : Unit)) ∘ₗ pointFreePart R ∘ₗ
      (closingEquiv R).symm.toLinearMap ∘ₗ chi R)
    (g := killColour ()) (JacobiModule.linearMap_ext fun D hD => ?_) v
  have hA : ∀ o, (D.attachLegs (fun _ : Unit => (none : Option Empty)) o).HasNoClosedComponent :=
    fun o => hD.reboundary _ _ (attachEnd_bijective D.numPoints _ D.colour o)
  have hterm : ∀ o, (closingEquiv R).symm
      (cls R (D.attachLegs (fun _ : Unit => (none : Option Empty)) o)) =
      cls R ((D.attachLegs (fun _ : Unit => (none : Option Empty)) o).mapSkeleton
        intervalToCircle.symm) := fun o => by
    let A := D.attachLegs (fun _ : Unit => (none : Option Empty)) o
    have hE : (A.mapSkeleton intervalToCircle.symm).HasNoClosedComponent :=
      (hA o).reboundary _ _ (mapSkeletonEnd_bijective A.numPoints intervalToCircle.symm)
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [cls_of hE, closingEquiv_mk]
    exact (cls_eq_of_iso (Classical.choice (A.isoMapSkeletonSymm intervalToCircle.symm))).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, chi, symmetrizeLegs_mk, attachMean,
    attachSum, map_smul, map_sum, hterm]
  rcases Nat.eq_zero_or_pos D.numLegs with h0 | h0
  · have he : attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => (Fin.cast h0 j).elim0
    have hone : ∀ o, mapColour R (fun e : Empty => (e.elim : Unit)) (pointFreePart R
        (cls R ((D.attachLegs (fun _ : Unit => (none : Option Empty)) o).mapSkeleton
          intervalToCircle.symm))) = JacobiModule.mk D hD := fun o => by
      let E := (D.attachLegs (fun _ : Unit => (none : Option Empty)) o).mapSkeleton
        intervalToCircle.symm
      have hE : E.HasNoClosedComponent := (hA o).reboundary _ _
        (mapSkeletonEnd_bijective _ intervalToCircle.symm)
      have hk : ∀ x, E.numPoints x = 0 := fun x => by
        obtain ⟨y, rfl⟩ := intervalToCircle.symm.surjective x
        show ((D.attachLegs (fun _ : Unit => (none : Option Empty)) o).mapSkeleton
          intervalToCircle.symm).numPoints (intervalToCircle.symm y) = 0
        rw [mapSkeleton_numPoints]
        rcases y with y | y
        · obtain rfl : y = Fin.last 0 := Subsingleton.elim _ _
          show attachPoints D.numPoints
            (attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour).card
            (.inl (Fin.last _)) = 0
          rw [attachPoints, Sum.elim_inl, he]
          exact Fin.snoc_last _ _
        · exact y.elim0
      have hF : (E.forgetSkeleton hk).HasNoClosedComponent :=
        hE.reboundary _ _ (forgetEnd_bijective hk)
      rw [pointFreePart_cls hE, forgetClass_of R hk, cls_of hF, mapColour_mk]
      have hv : D.numVertices = 0 := numVertices_eq_zero_of_numLegs_eq_zero hD h0
      refine JacobiModule.mk_eq_of_iso _ _
        { vertexEquiv := Equiv.refl (Fin D.numVertices)
          rotation := fun _ => 0
          numPoints_eq := funext fun x => x.elim Fin.elim0 Fin.elim0
          pointPerm := fun _ => 1
          isRenumbering := Skeleton.isRenumbering_one _
          legEquiv := finCongr ((numLegs_eq_zero E).trans h0.symm)
          colour_comp := fun j => (Fin.cast (numLegs_eq_zero E) j).elim0
          mate_comm := by
            rintro (⟨w, _⟩ | ⟨x, _⟩ | j)
            · exact (Fin.cast hv w).elim0
            · exact x.elim Fin.elim0 Fin.elim0
            · exact (Fin.cast (numLegs_eq_zero E) j).elim0 }
    rw [killColour_mk_of_free hD fun j => (Fin.cast h0 j).elim0,
      Finset.sum_congr rfl fun o _ => hone o, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Finset.equivFin _).symm, Fintype.card_fin, orderWeight, he]
    simp [← Nat.cast_smul_eq_nsmul R]
  · rw [killColour_mk_of_leg hD (j := ⟨0, h0⟩) rfl]
    refine (congrArg _ (Finset.sum_eq_zero fun o _ => ?_)).trans (smul_zero _)
    have hE : ((D.attachLegs (fun _ : Unit => (none : Option Empty)) o).mapSkeleton
        intervalToCircle.symm).HasNoClosedComponent :=
      (hA o).reboundary _ _ (mapSkeletonEnd_bijective _ intervalToCircle.symm)
    rw [pointFreePart_cls (D := (D.attachLegs _ o).mapSkeleton intervalToCircle.symm) hE,
      forgetClass_of_not R (x := intervalToCircle.symm (.inl (Fin.last _))) ?_, map_zero]
    rw [mapSkeleton_numPoints]
    show attachPoints D.numPoints
      (attachedLegs (fun _ : Unit => (none : Option Empty)) D.colour).card (.inl (Fin.last _)) ≠ 0
    rw [attachPoints, Sum.elim_inl, Fin.snoc_last]
    exact (Finset.card_pos.2 ⟨⟨0, h0⟩, by simp [attachedLegs]⟩).ne'

/-- If `wheeling` holds, symmetrisation after the wheeling map, cut open, is a map of algebras. -/
def wheeledChiHom
    (hone : chi R (wheelingMap R () 1) = closingEquiv R 1)
    (hmul : ∀ a b : OpenJacobiSpace R Unit, chi R (wheelingMap R () (a * b)) =
      connectedSum R (chi R (wheelingMap R () a)) (chi R (wheelingMap R () b))) :
    OpenJacobiSpace R Unit →ₐ[R] ClosedJacobiSpace R Skeleton.interval :=
  AlgHom.ofLinearMap ((closingEquiv R).symm.toLinearMap ∘ₗ chi R ∘ₗ wheelingMap R ())
    ((LinearEquiv.symm_apply_eq _).2 hone) fun a b => by
      refine (LinearEquiv.symm_apply_eq _).2 ((hmul a b).trans ?_)
      refine Eq.trans ?_ (connectedSum_closingEquiv R _ _)
      exact congrArg₂ (fun u v => connectedSum R u v) ((closingEquiv R).apply_symm_apply _).symm
        ((closingEquiv R).apply_symm_apply _).symm

section Uniqueness

variable
  (hmod : ∀ (b : OpenJacobiSpace R Unit) (u : OpenJacobiSpace R (Fin 2)),
    ∃ v, mixedSymmetrization R (finSuccEquiv 1)
      ((linkRelations R).mkQ
        (wheelingMap R 0 (OpenJacobiSpace.mapColour R (fun _ => (0 : Fin 2)) b * u))) =
      connectedSumAction R (chi R (wheelingMap R () b)) v)
  (hbij : Function.Bijective fun v : OpenJacobiSpace R Unit => chi R (wheelingMap R () v))
  (hone : chi R (wheelingMap R () 1) = closingEquiv R 1)
  (hmul : ∀ a b : OpenJacobiSpace R Unit, chi R (wheelingMap R () (a * b)) =
    connectedSum R (chi R (wheelingMap R () a)) (chi R (wheelingMap R () b)))
  {Ψ : ClosedJacobiSpace R Skeleton.circle →ₗ[R] ClosedJacobiSpace R Skeleton.circle}
  (hΨ : ∀ v : OpenJacobiSpace R Unit, Ψ (chi R v) = chi R (legScale (fun _ : Unit => (2 : R)) v))
  {t : ClosedJacobiSpace R Skeleton.interval}
  (ht : chi R (wheelingMap R () (strutClass R () ())) = closingEquiv R t)
  {x : ℕ → ClosedJacobiSpace R Skeleton.interval}

include hmod hbij hone hmul hΨ ht

/-- The only solution of the doubling equation is the symmetrisation of the wheels element. -/
theorem closingEquiv_eq_chi_wheelsElement (hx0 : x 0 = 1)
    (hxp : ∀ n, n ≠ 0 → pointFreePart R (x n) = 0)
    (heq : ∀ n, Ψ (closingEquiv R (∑ q ∈ antidiagonal n,
        x q.1 * dividedPow R q.2 (algebraMap ℚ R (1 / 4) • t))) =
      closingEquiv R (∑ q ∈ antidiagonal n, x q.1 * dividedPow R q.2 t))
    (n : ℕ) :
    closingEquiv R (x n) = chi R (GradedCompletion.component n (wheelsElement R)) := by
  let Y := wheeledChiHom hone hmul
  have hY : ∀ v, closingEquiv R (Y v) = chi R (wheelingMap R () v) := fun v =>
    (closingEquiv R).apply_symm_apply _
  let Ω : ℕ → OpenJacobiSpace R Unit := fun m => GradedCompletion.component m (wheelsElement R)
  have hWΩ : ∀ m, wheelingMap R () (Ω m) = Ω m := wheelingMap_component_wheelsElement hmod
  suffices h : ∀ m, x m = Y (Ω m) by rw [h, hY, hWΩ]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hx0, show Ω 0 = 1 from component_zero_wheelsElement, map_one]
  have hYt : Y (strutClass R () ()) = t :=
    (closingEquiv R).injective ((hY _).trans ht)
  obtain ⟨d, hd⟩ : ∃ d, x n = Y (Ω n) + Y d := by
    obtain ⟨z, hz⟩ := hbij.2 (closingEquiv R (x n))
    refine ⟨z - Ω n, (closingEquiv R).injective ?_⟩
    rw [map_sub, add_sub_cancel, hY]
    exact hz.symm
  have hsum : ∀ a : R, (∑ q ∈ antidiagonal n, x q.1 * dividedPow R q.2 (a • t)) =
      Y ((∑ q ∈ antidiagonal n, Ω q.1 * dividedPow R q.2 (a • strutClass R () ())) + d) := by
    intro a
    have hmem : (n, 0) ∈ antidiagonal n := by simp
    rw [map_add, map_sum, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [map_mul, map_dividedPow, map_smul, hYt, dividedPow_zero, mul_one, hd]
    rw [add_right_comm]
    refine congrArg (fun v => Y (Ω n) + v + Y d) (Finset.sum_congr rfl fun q hq => ?_)
    rw [mem_erase, mem_antidiagonal] at hq
    rw [ih q.1 (lt_of_le_of_ne (by omega) fun e => hq.1 (Prod.ext e (by show q.2 = 0; omega)))]
  have h1 := hsum 1
  rw [one_smul, one_smul] at h1
  have key := heq n
  rw [hsum, h1, hY, hY, hΨ] at key
  have hW := chi_bijective.1 key
  rw [map_add, map_add, map_add,
    legScale_two_wheelingMap_strutProduct hmod n, add_left_cancel_iff] at hW
  have hK : killColour () d = 0 := by
    have hθ := mapColour_pointFreePart_closingEquiv_symm_chi (R := R) (wheelingMap R () d)
    rw [killColour_wheelingMap] at hθ
    rw [← hθ]
    show OpenJacobiSpace.mapColour R _ (pointFreePart R (Y d)) = 0
    have hYΩ : OpenJacobiSpace.mapColour R (fun e : Empty => (e.elim : Unit))
        (pointFreePart R (Y (Ω n))) = 0 :=
      (mapColour_pointFreePart_closingEquiv_symm_chi _).trans ((killColour_wheelingMap _).trans
        (killColour_eq_zero_of_mem_degreePart hn (GradedCompletion.component_mem n _)))
    have e := congrArg (fun v => OpenJacobiSpace.mapColour R (fun e : Empty => (e.elim : Unit))
      (pointFreePart R v)) hd
    simp only [hxp n hn, map_zero, map_add, hYΩ, zero_add] at e
    exact e.symm
  have hWd : wheelingMap R () d = 0 := by
    rw [eq_killColour_of_legScale_two_eq hW, killColour_wheelingMap, hK]
  rw [hd, show Y d = 0 from (closingEquiv R).injective (by rw [hY, hWd, map_zero, map_zero]),
    add_zero]

end Uniqueness

end Canon.FiniteType
