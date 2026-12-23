/-
The group of two discs as the normalised framed automorphisms of two holes.
-/
import Canon.Lemmas.StableMappingClass.Closing.Bridge.DiscModel
import Canon.Lemmas.StableMappingClass.Closing.Push.Fill
import Canon.Lemmas.StableMappingClass.Kappa.TwoDisc

/-!
# Two holes and two discs

The group of a surface with two holes, based on the first, is `F * ⟨c⟩` with the first hole the
inverse of `R c` and the second `c`, and forgetting `c` is filling the second hole.  An
automorphism of `F` carrying `R` to `R` or its inverse lifts, so every marking of a surface with
one circle lifts to one with two, in which the normalised framed automorphisms are the pairs of
two discs.

## Main definitions

* `StableMappingClass.Recon.IsDiscMarking j t`: `j` reads two holes as two discs, `t` away.
* `StableMappingClass.Recon.discPairHom j t`: the pair of a normalised framed automorphism.

## Main results

* `StableMappingClass.Recon.exists_isDiscMarking`: markings lift.
* `StableMappingClass.Recon.IsDiscMarking.bijective_codRestrict`: the pairs make up the group of
  two discs.
-/

open Surface (surfaceRelator)
open StableMappingClass.Kappa (DiscFree DiscPair incl forget disc forget_disc forget_incl)

noncomputable section

namespace StableMappingClass.Recon

open StableMappingClass.Closing (holedGroup handleHom handleProd handleEquiv holedMap fillMap
  normalisedAut)

variable {g : ℕ}

/-- The loops of two holes in `F * ⟨c⟩`. -/
def discOfHoled (g : ℕ) : holedGroup g 1 →* DiscFree g :=
  FreeGroup.lift (Sum.elim (fun x => disc⁻¹ * incl (FreeGroup.of x) * disc)
    fun _ => (incl (surfaceRelator g) * disc)⁻¹)

/-- The inverse reading. -/
def holedOfDisc (g : ℕ) : DiscFree g →* holedGroup g 1 :=
  FreeGroup.lift fun o => o.elim (Closing.circle g 1 (Fin.last 1))
    fun x => Closing.circle g 1 (Fin.last 1) * FreeGroup.of (Sum.inl x) *
      (Closing.circle g 1 (Fin.last 1))⁻¹

/-- On the handles the reading is conjugation by the loop of the disc. -/
theorem discOfHoled_handleHom (y : FreeGroup (Fin g ⊕ Fin g)) :
    discOfHoled g (handleHom g 1 y) = disc⁻¹ * incl y * disc := by
  refine (DFunLike.congr_fun (FreeGroup.ext_hom ((discOfHoled g).comp (handleHom g 1))
    ((MulAut.conj (disc : DiscFree g)⁻¹).toMonoidHom.comp incl) fun x => ?_) y).trans ?_
  · simp [discOfHoled, handleHom]
  · simp

/-- The second hole is the loop of the disc. -/
theorem discOfHoled_last : discOfHoled g (Closing.circle g 1 (Fin.last 1)) = disc := by
  simp only [Closing.circle, Fin.lastCases_last, map_inv, map_mul, handleProd,
    discOfHoled_handleHom]
  simp [discOfHoled, mul_assoc]

/-- The reading as an isomorphism. -/
def holedDiscEquiv (g : ℕ) : holedGroup g 1 ≃* DiscFree g :=
  (discOfHoled g).toMulEquiv (holedOfDisc g)
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with x | i
      · simp [discOfHoled, holedOfDisc, disc, incl, mul_assoc]
      · obtain rfl := Fin.fin_one_eq_zero i
        have h : holedOfDisc g (incl (surfaceRelator g)) =
            Closing.circle g 1 (Fin.last 1) * handleProd g 1 *
              (Closing.circle g 1 (Fin.last 1))⁻¹ := by
          refine (DFunLike.congr_fun (FreeGroup.ext_hom ((holedOfDisc g).comp incl)
            ((MulAut.conj (Closing.circle g 1 (Fin.last 1))).toMonoidHom.comp (handleHom g 1))
            fun x => ?_) (surfaceRelator g)).trans rfl
          simp [holedOfDisc, incl, handleHom]
        simp only [discOfHoled, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr,
          map_inv, map_mul, MonoidHom.id_apply, h]
        have hd : holedOfDisc g disc = Closing.circle g 1 (Fin.last 1) := by
          simp [holedOfDisc, disc]
        have hc : Closing.circle g 1 (Fin.last 1) =
            (handleProd g 1 * FreeGroup.of (Sum.inr 0))⁻¹ := by
          rw [Closing.circle, Fin.lastCases_last]
          simp
        rw [hd, hc]
        group)
    (FreeGroup.ext_hom _ _ fun o => by
      rcases o with _ | x
      · exact (congrArg (discOfHoled g) (by simp [holedOfDisc])).trans discOfHoled_last
      · simp only [holedOfDisc, MonoidHom.comp_apply, FreeGroup.lift_apply_of, Option.elim_some,
          map_mul, map_inv, discOfHoled_last, MonoidHom.id_apply]
        simp [discOfHoled, incl, mul_assoc])

/-- The first hole is the inverse of `R c`. -/
theorem holedDiscEquiv_zero :
    holedDiscEquiv g (Closing.circle g 1 0) = (incl (surfaceRelator g) * disc)⁻¹ := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Closing.circle_castSucc]
  simp [holedDiscEquiv, discOfHoled]

/-- Forgetting the disc is filling the second hole. -/
theorem forget_holedDiscEquiv (y : holedGroup g 1) :
    forget (holedDiscEquiv g y) = (handleEquiv g).symm (holedMap g (fillMap 0) y) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom (forget.comp (holedDiscEquiv g).toMonoidHom)
    ((handleEquiv g).symm.toMonoidHom.comp (holedMap g (fillMap 0))) fun o => ?_) y
  rcases o with x | i
  · refine Eq.trans (b := FreeGroup.of x) ?_ ((MulEquiv.symm_apply_eq _).2 ?_ :
      (handleEquiv g).symm (holedMap g (fillMap 0) (FreeGroup.of (Sum.inl x))) =
        FreeGroup.of x).symm
    · simp [holedDiscEquiv, discOfHoled, forget, disc, incl]
    · simp [handleHom]
  · obtain rfl := Fin.fin_one_eq_zero i
    have h : holedMap g (fillMap 0) (FreeGroup.of (Sum.inr 0) : holedGroup g 1) =
        (handleEquiv g (surfaceRelator g))⁻¹ := by
      rw [← Closing.circle_castSucc, Closing.holedMap_fillMap_castSucc, Closing.circle_zero,
        Closing.handleEquiv_apply]
    show forget (discOfHoled g (FreeGroup.of (Sum.inr 0))) = (handleEquiv g).symm _
    rw [h, map_inv, MulEquiv.symm_apply_apply]
    simp [discOfHoled]

/-- An automorphism of `F` with the values on the generators and the disc. -/
def liftEnd (θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)) (d : DiscFree g) :
    DiscFree g →* DiscFree g :=
  FreeGroup.lift fun o => o.elim d fun x => incl (θ (FreeGroup.of x))

/-- The lift on the surface. -/
theorem liftEnd_incl (θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (d : DiscFree g) (v : FreeGroup (Fin g ⊕ Fin g)) : liftEnd θ d (incl v) = incl (θ v) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((liftEnd θ d).comp incl) (incl.comp θ) fun x => by
    simp [liftEnd, incl]) v

/-- The lift on the disc. -/
theorem liftEnd_disc (θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (d : DiscFree g) : liftEnd θ d disc = d := by
  simp [liftEnd, disc]

/-- Forgetting the disc undoes the lift, when the image of the disc dies. -/
theorem forget_liftEnd (θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (d : DiscFree g) (hd : forget d = 1) (y : DiscFree g) :
    forget (liftEnd θ d y) = θ (forget y) :=
  DFunLike.congr_fun (Kappa.hom_ext (f := forget.comp (liftEnd θ d)) (f' := θ.comp forget)
    (fun v => by simp [liftEnd_incl]) (by simp [liftEnd_disc, hd])) y

/-- `j` reads the group of two holes as `F * ⟨c⟩`: the first hole is `R c` up to direction and
the second, conjugated by `t`, is `c` up to direction. -/
structure IsDiscMarking (j : holedGroup g 1 ≃* DiscFree g) (t : DiscFree g) : Prop where
  zero : j (Closing.circle g 1 0) = incl (surfaceRelator g) * disc ∨
    j (Closing.circle g 1 0) = (incl (surfaceRelator g) * disc)⁻¹
  last : t * j (Closing.circle g 1 (Fin.last 1)) * t⁻¹ = disc ∨
    t * j (Closing.circle g 1 (Fin.last 1)) * t⁻¹ = disc⁻¹

/-- **Markings lift to two discs**: an automorphism carrying `R` to `R` or its inverse is covered
by a reading of two holes. -/
theorem exists_isDiscMarking (θ : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (hθ : θ (surfaceRelator g) = surfaceRelator g ∨ θ (surfaceRelator g) = (surfaceRelator g)⁻¹) :
    ∃ (j : holedGroup g 1 ≃* DiscFree g) (t : DiscFree g), IsDiscMarking j t ∧
      ∀ y, forget (j y) = θ ((handleEquiv g).symm (holedMap g (fillMap 0) y)) := by
  have hθ' : θ⁻¹ (surfaceRelator g) = surfaceRelator g ∧ θ (surfaceRelator g) = surfaceRelator g ∨
      θ⁻¹ (surfaceRelator g) = (surfaceRelator g)⁻¹ ∧
        θ (surfaceRelator g) = (surfaceRelator g)⁻¹ := by
    rcases hθ with h | h
    · exact Or.inl ⟨(MulEquiv.symm_apply_eq _).2 h.symm, h⟩
    · exact Or.inr ⟨(MulEquiv.symm_apply_eq _).2 (by rw [map_inv, h, inv_inv]), h⟩
  have key : ∀ d t : DiscFree g, forget d = 1 →
      (∀ φ : MulAut (FreeGroup (Fin g ⊕ Fin g)), φ = θ ∨ φ = θ⁻¹ →
        liftEnd φ⁻¹.toMonoidHom d d = disc) →
      (liftEnd θ.toMonoidHom d (incl (surfaceRelator g) * disc) = incl (surfaceRelator g) * disc ∨
        liftEnd θ.toMonoidHom d (incl (surfaceRelator g) * disc) =
          (incl (surfaceRelator g) * disc)⁻¹) →
      (t * d * t⁻¹ = disc ∨ t * d * t⁻¹ = disc⁻¹) →
      ∃ (j : holedGroup g 1 ≃* DiscFree g) (t : DiscFree g), IsDiscMarking j t ∧
        ∀ y, forget (j y) = θ ((handleEquiv g).symm (holedMap g (fillMap 0) y)) := by
    intro d t hd hdd hR ht
    let T : DiscFree g ≃* DiscFree g :=
      (liftEnd θ.toMonoidHom d).toMulEquiv (liftEnd θ⁻¹.toMonoidHom d)
        (Kappa.hom_ext (fun v => by simp [liftEnd_incl])
          (by
            have h := hdd θ (Or.inl rfl)
            simpa [liftEnd_disc] using h))
        (Kappa.hom_ext (fun v => by simp [liftEnd_incl])
          (by
            have h := hdd θ⁻¹ (Or.inr rfl)
            rw [inv_inv] at h
            simpa [liftEnd_disc] using h))
    refine ⟨(holedDiscEquiv g).trans T, t, ⟨?_, ?_⟩, fun y => ?_⟩
    · show T (holedDiscEquiv g (Closing.circle g 1 0)) = _ ∨
        T (holedDiscEquiv g (Closing.circle g 1 0)) = _
      rw [holedDiscEquiv_zero, map_inv]
      rcases hR with h | h
      · exact Or.inr (congrArg Inv.inv h)
      · exact Or.inl ((congrArg Inv.inv h).trans (inv_inv _))
    · show t * T (holedDiscEquiv g (Closing.circle g 1 (Fin.last 1))) * t⁻¹ = _ ∨
        t * T (holedDiscEquiv g (Closing.circle g 1 (Fin.last 1))) * t⁻¹ = _
      rw [show holedDiscEquiv g (Closing.circle g 1 (Fin.last 1)) = disc from discOfHoled_last,
        show T disc = d from liftEnd_disc _ _]
      exact ht
    · show forget (liftEnd θ.toMonoidHom d (holedDiscEquiv g y)) = _
      rw [forget_liftEnd _ _ hd, forget_holedDiscEquiv]
      rfl
  rcases hθ' with ⟨h', h⟩ | ⟨h', h⟩
  · refine key disc 1 forget_disc (fun φ _ => liftEnd_disc _ _) (Or.inl ?_) (Or.inl (by simp))
    simp [liftEnd_incl, liftEnd_disc, h]
  · refine key (incl (surfaceRelator g) * disc⁻¹ * (incl (surfaceRelator g))⁻¹)
      (incl (surfaceRelator g))⁻¹ (by simp) (fun φ hφ => ?_) (Or.inr ?_) (Or.inr (by group))
    · have e : φ⁻¹ (surfaceRelator g) = (surfaceRelator g)⁻¹ := by
        rcases hφ with rfl | rfl
        · exact h'
        · rw [inv_inv]; exact h
      simp [liftEnd_incl, liftEnd_disc, e, mul_assoc]
    · simp [liftEnd_incl, liftEnd_disc, h, mul_assoc]

/-- The pair of a normalised framed automorphism in a reading of two holes. -/
def discPairHom (j : holedGroup g 1 ≃* DiscFree g) (t : DiscFree g) :
    normalisedAut g 1 0 →* DiscPair g :=
  MonoidHom.mk'
    (fun s => ⟨t * j (s.1.1.left (Fin.last 1)) * (MulAut.congr j s.1.1.right t)⁻¹,
      MulAut.congr j s.1.1.right⟩)
    fun s s' => by
      refine SemidirectProduct.ext ?_ (map_mul (MulAut.congr j) s.1.1.right s'.1.1.right)
      show t * j (s.1.1.left (Fin.last 1) * s.1.1.right (s'.1.1.left (Fin.last 1))) *
          (MulAut.congr j (s.1.1.right * s'.1.1.right) t)⁻¹ =
        t * j (s.1.1.left (Fin.last 1)) * (MulAut.congr j s.1.1.right t)⁻¹ *
          MulAut.congr j s.1.1.right (t * j (s'.1.1.left (Fin.last 1)) *
            (MulAut.congr j s'.1.1.right t)⁻¹)
      rw [map_mul (MulAut.congr j), MulAut.mul_apply, map_mul, map_mul, map_mul, map_inv,
        show MulAut.congr j s.1.1.right (j (s'.1.1.left (Fin.last 1))) =
          j (s.1.1.right (s'.1.1.left (Fin.last 1))) from
          congrArg (fun z => j (s.1.1.right z)) (j.symm_apply_apply _)]
      group

namespace IsDiscMarking

variable {j : holedGroup g 1 ≃* DiscFree g} {t : DiscFree g} (h : IsDiscMarking j t)
include h

/-- The pairs lie in the group of two discs. -/
theorem discPairHom_mem (s : normalisedAut g 1 0) : discPairHom j t s ∈ Kappa.discGroup g := by
  have e : ∀ y, MulAut.congr j s.1.1.right (j y) = j (s.1.1.right y) := fun y =>
    congrArg (fun z => j (s.1.1.right z)) (j.symm_apply_apply _)
  have h0 := congrArg j (Closing.apply_circle_of_mem s.2)
  rw [← e] at h0
  refine ⟨?_, ?_⟩
  · show MulAut.congr j s.1.1.right _ = _
    rcases h.zero with hz | hz <;> rw [hz] at h0
    · exact h0
    · exact inv_injective ((map_inv _ _).symm.trans h0)
  · show MulAut.congr j s.1.1.right disc =
      (t * j (s.1.1.left (Fin.last 1)) * (MulAut.congr j s.1.1.right t)⁻¹)⁻¹ * disc *
        (t * j (s.1.1.left (Fin.last 1)) * (MulAut.congr j s.1.1.right t)⁻¹)
    have h1 := congrArg j (s.1.2 (Fin.last 1))
    rw [← e, map_mul, map_mul, map_inv] at h1
    rcases h.last with hl | hl
    · rw [← hl, map_mul, map_mul, map_inv, h1]
      group
    · have hl' : disc = (t * j (Closing.circle g 1 (Fin.last 1)) * t⁻¹)⁻¹ := by rw [hl, inv_inv]
      rw [hl', map_inv, map_mul, map_mul, map_inv, h1]
      group

/-- **The pairs make up the group of two discs**, each once. -/
theorem bijective_codRestrict :
    Function.Bijective ((discPairHom j t).codRestrict (Kappa.discGroup g) h.discPairHom_mem) := by
  refine ⟨fun s s' hs => ?_, fun x => ?_⟩
  · have hs' := congrArg Subtype.val hs
    have hr : s.1.1.right = s'.1.1.right :=
      (MulAut.congr j).injective (congrArg SemidirectProduct.right hs')
    have hl := congrArg SemidirectProduct.left hs'
    refine Subtype.ext (Subtype.ext (SemidirectProduct.ext (funext fun i => ?_) hr))
    induction i using Fin.lastCases with
    | cast i =>
      obtain rfl := Fin.fin_one_eq_zero i
      exact (Closing.mem_normalisedAut.1 s.2).trans (Closing.mem_normalisedAut.1 s'.2).symm
    | last =>
      refine j.injective ?_
      change t * j (s.1.1.left (Fin.last 1)) * (MulAut.congr j s.1.1.right t)⁻¹ =
        t * j (s'.1.1.left (Fin.last 1)) * (MulAut.congr j s'.1.1.right t)⁻¹ at hl
      rw [hr] at hl
      exact mul_left_cancel (mul_right_cancel hl)
  · let φ : MulAut (holedGroup g 1) := (MulAut.congr j).symm x.1.right
    let w : Fin 2 → holedGroup g 1 :=
      Fin.lastCases (j.symm (t⁻¹ * x.1.left * x.1.right t)) fun _ => 1
    have e : ∀ y, j (φ y) = x.1.right (j y) := fun y => by simp [φ]
    have hmem : (⟨w, φ⟩ : Closing.FramedPair g 1) ∈ Closing.framedAut g 1 := fun i => by
      refine j.injective ((e _).trans ?_)
      induction i using Fin.lastCases with
      | cast i =>
        obtain rfl := Fin.fin_one_eq_zero i
        simp only [w, Fin.lastCases_castSucc, inv_one, one_mul, mul_one]
        rcases h.zero with hz | hz <;>
          rw [show j (Closing.circle g 1 (0 : Fin 1).castSucc) = _ from hz]
        · exact x.2.1
        · rw [map_inv, x.2.1]
      | last =>
        simp only [w, Fin.lastCases_last, map_mul, map_inv, MulEquiv.apply_symm_apply]
        have hx : x.1.right disc = x.1.left⁻¹ * disc * x.1.left := x.2.2
        rcases h.last with hl | hl
        · have hc : j (Closing.circle g 1 (Fin.last 1)) = t⁻¹ * disc * t := by rw [← hl]; group
          rw [hc, map_mul, map_mul, map_inv, hx]
          group
        · have hc : j (Closing.circle g 1 (Fin.last 1)) = t⁻¹ * disc⁻¹ * t := by rw [← hl]; group
          rw [hc, map_mul, map_mul, map_inv, map_inv, hx]
          group
    refine ⟨⟨⟨⟨w, φ⟩, hmem⟩, Closing.mem_normalisedAut.2
        (show w (0 : Fin 1).castSucc = 1 from Fin.lastCases_castSucc _)⟩,
      Subtype.ext (SemidirectProduct.ext ?_ ((MulAut.congr j).apply_symm_apply _))⟩
    show t * j (w (Fin.last 1)) * (MulAut.congr j φ t)⁻¹ = x.1.left
    simp only [w, φ, Fin.lastCases_last, MulEquiv.apply_symm_apply]
    group

end IsDiscMarking

end StableMappingClass.Recon
