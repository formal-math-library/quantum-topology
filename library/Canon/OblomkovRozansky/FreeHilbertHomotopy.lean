import Canon.OblomkovRozansky.FreeHilbertComplex

/-!
# Homotopic maps of periodic complexes

Two maps of periodic complexes that differ by the commutator of the differentials with an operator
of degree `-1` become equal in the derived category: both factor through a cylinder, whose
projection is a quasi-isomorphism.

## Main results

* `OblomkovRozansky.PeriodicComplex.Q_map_eq_of_homotopy`
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple (functions)

variable {n : ℕ} (P : PeriodicComplex n)

/-- The action on three copies of a complex, the third shifted by the weight of `t`. -/
def cylinderRep : Representation ℂ (EquivGroup Unit n 1) (P.carrier × P.carrier × P.carrier) where
  toFun h := (P.rep h).prodMap ((P.rep h).prodMap ((h.2.2.2 : ℂ) • P.rep h))
  map_one' := by refine LinearMap.ext fun ⟨a, b, c⟩ => ?_; simp
  map_mul' g h := by
    refine LinearMap.ext fun ⟨a, b, c⟩ => ?_
    simp [smul_smul, mul_comm]

/-- The parity of the cylinder. -/
def cylinderSign : P.carrier × P.carrier × P.carrier →ₗ[functions n] P.carrier × P.carrier × P.carrier :=
  P.sign.prodMap (P.sign.prodMap (-P.sign))

/-- The differential of the cylinder: `(a, b, c) ↦ (d a + c, d b - c, - d c)`. -/
def cylinderDifferential :
    P.carrier × P.carrier × P.carrier →ₗ[functions n] P.carrier × P.carrier × P.carrier where
  toFun x := (P.differential x.1 + x.2.2, P.differential x.2.1 - x.2.2, -P.differential x.2.2)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [map_add] <;> abel
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [smul_add, smul_sub]

theorem cylinderRep_apply (h : EquivGroup Unit n 1) (a b c : P.carrier) :
    P.cylinderRep h (a, b, c) = (P.rep h a, P.rep h b, (h.2.2.2 : ℂ) • P.rep h c) :=
  rfl

theorem cylinderSign_apply (a b c : P.carrier) :
    P.cylinderSign (a, b, c) = (P.sign a, P.sign b, -P.sign c) :=
  rfl

theorem cylinderDifferential_apply (a b c : P.carrier) :
    P.cylinderDifferential (a, b, c) =
      (P.differential a + c, P.differential b - c, -P.differential c) :=
  rfl

theorem muScalar_mem :
    (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)) ∈ equivGroupRing unitFunctions n 1 :=
  Algebra.subset_adjoin (Or.inr (by simp))

/-- The cylinder of a complex. -/
def cylinder : PeriodicComplex n where
  carrier := P.carrier × P.carrier × P.carrier
  rep := P.cylinderRep
  rational x := by
    obtain ⟨a, b, c⟩ := x
    let i₁ : P.carrier →ₗ[ℂ] P.carrier × P.carrier × P.carrier :=
      LinearMap.inl ℂ P.carrier (P.carrier × P.carrier)
    let i₂ : P.carrier →ₗ[ℂ] P.carrier × P.carrier × P.carrier :=
      (LinearMap.inr ℂ P.carrier (P.carrier × P.carrier)).comp
        (LinearMap.inl ℂ P.carrier P.carrier)
    let i₃ : P.carrier →ₗ[ℂ] P.carrier × P.carrier × P.carrier :=
      (LinearMap.inr ℂ P.carrier (P.carrier × P.carrier)).comp
        (LinearMap.inr ℂ P.carrier P.carrier)
    convert add_mem (add_mem (linearMap_comp_mem_regularMaps i₁ (P.rational a))
      (linearMap_comp_mem_regularMaps i₂ (P.rational b)))
      (linearMap_comp_mem_regularMaps i₃ (smul_mem_regularMaps muScalar_mem (P.rational c))) using 1
    funext h
    simp [cylinderRep, i₁, i₂, i₃]
  rep_smul h f x := by
    simp [cylinderRep, P.rep_smul, smul_comm (h.2.2.2 : ℂ) (functionRep n h f)]
  sign := P.cylinderSign
  sign_sign x := by simp [cylinderSign, P.sign_sign]
  sign_rep h x := by
    simp [cylinderRep, cylinderSign, P.sign_rep, LinearMap.map_smul_of_tower]
  differential := P.cylinderDifferential
  differential_differential x := by simp [cylinderDifferential, P.differential_differential]
  sign_differential x := by
    obtain ⟨a, b, c⟩ := x
    simp [cylinderSign, cylinderDifferential, P.sign_differential]
    refine ⟨?_, ?_⟩ <;> abel
  differential_rep h x := by
    obtain ⟨a, b, c⟩ := x
    simp [cylinderRep, cylinderDifferential, P.differential_rep, LinearMap.map_smul_of_tower,
      smul_add, smul_sub, smul_smul]

/-- The first end of the cylinder. -/
def cylinderInl : P ⟶ P.cylinder where
  linear := LinearMap.inl (functions n) P.carrier (P.carrier × P.carrier)
  map_rep h m := show ((P.rep h m, (0 : P.carrier), (0 : P.carrier)) : _ × _ × _) =
    P.cylinderRep h (m, 0, 0) by simp [cylinderRep_apply]
  map_sign m := show ((P.sign m, (0 : P.carrier), (0 : P.carrier)) : _ × _ × _) =
    P.cylinderSign (m, 0, 0) by simp [cylinderSign_apply]
  map_differential m := show ((P.differential m, (0 : P.carrier), (0 : P.carrier)) : _ × _ × _) =
    P.cylinderDifferential (m, 0, 0) by simp [cylinderDifferential_apply]

/-- The second end of the cylinder. -/
def cylinderInr : P ⟶ P.cylinder where
  linear := (LinearMap.inr (functions n) P.carrier (P.carrier × P.carrier)).comp
    (LinearMap.inl (functions n) P.carrier P.carrier)
  map_rep h m := show (((0 : P.carrier), P.rep h m, (0 : P.carrier)) : _ × _ × _) =
    P.cylinderRep h (0, m, 0) by simp [cylinderRep_apply]
  map_sign m := show (((0 : P.carrier), P.sign m, (0 : P.carrier)) : _ × _ × _) =
    P.cylinderSign (0, m, 0) by simp [cylinderSign_apply]
  map_differential m := show (((0 : P.carrier), P.differential m, (0 : P.carrier)) : _ × _ × _) =
    P.cylinderDifferential (0, m, 0) by simp [cylinderDifferential_apply]

/-- The projection of the cylinder. -/
def cylinderProj : P.cylinder ⟶ P where
  linear := LinearMap.fst (functions n) P.carrier (P.carrier × P.carrier) +
    (LinearMap.fst (functions n) P.carrier P.carrier).comp
      (LinearMap.snd (functions n) P.carrier (P.carrier × P.carrier))
  map_rep h := fun (a, b, c) => show P.rep h a + P.rep h b = P.rep h (a + b) by rw [map_add]
  map_sign := fun (a, b, c) => show P.sign a + P.sign b = P.sign (a + b) by rw [map_add]
  map_differential := fun (a, b, c) =>
    show (P.differential a + c) + (P.differential b - c) = P.differential (a + b) by
      rw [map_add]; abel

theorem cylinderInl_proj : P.cylinderInl ≫ P.cylinderProj = 𝟙 P :=
  Hom.ext (LinearMap.ext fun m => show m + 0 = m from add_zero m)

theorem cylinderInr_proj : P.cylinderInr ≫ P.cylinderProj = 𝟙 P :=
  Hom.ext (LinearMap.ext fun m => show 0 + m = m from zero_add m)

theorem homologyMap_cylinderProj_bijective :
    Function.Bijective (homologyMap P.cylinderProj) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨⟨a, b, c⟩, hx⟩ := x
      rw [homologyMap, endomorphismHomologyMap, Submodule.mapQ_apply,
        Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨u, hu⟩ := hq
      have hu' : P.differential u = a + b := hu
      have hx' : P.cylinderDifferential (a, b, c) = 0 := hx
      simp only [cylinderDifferential_apply, Prod.mk_eq_zero, sub_eq_zero] at hx'
      obtain ⟨-, h₂, -⟩ := hx'
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨((u, (0 : P.carrier), -b) : P.carrier × P.carrier × P.carrier), ?_⟩
      show P.cylinderDifferential (u, 0, -b) = (a, b, c)
      simp [cylinderDifferential_apply, hu', h₂]
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      refine ⟨Submodule.Quotient.mk ⟨P.cylinderInl.linear x.1, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, ← P.cylinderInl.map_differential, LinearMap.mem_ker.1 x.2, map_zero]
      · rw [homologyMap, endomorphismHomologyMap, Submodule.mapQ_apply]
        congr 1
        refine Subtype.ext ?_
        show x.1 + 0 = x.1
        exact add_zero _

theorem stableQuasiIsos_cylinderProj : stableQuasiIsos n P.cylinderProj := fun _ _ =>
  ⟨LocalizedModule.map_injective _ _ (homologyMap_cylinderProj_bijective P).1,
    LocalizedModule.map_surjective _ _ (homologyMap_cylinderProj_bijective P).2⟩

/-- Maps that differ by the commutator of the differentials with an operator of degree `-1` are
equal in the derived category. -/
theorem Q_map_eq_of_homotopy {P P' : PeriodicComplex n} (f g : P ⟶ P')
    (H : P.carrier →ₗ[functions n] P'.carrier)
    (hrep : ∀ h m, (h.2.2.2 : ℂ) • H (P.rep h m) = P'.rep h (H m))
    (hsign : ∀ m, P'.sign (H m) = -H (P.sign m))
    (hcomm : ∀ m, f.linear m - g.linear m = P'.differential (H m) + H (P.differential m)) :
    (stableQuasiIsos n).Q.map f = (stableQuasiIsos n).Q.map g := by
  let Φ : P.cylinder ⟶ P' :=
    { linear := f.linear.comp (LinearMap.fst (functions n) P.carrier (P.carrier × P.carrier)) +
        (g.linear.comp (LinearMap.fst (functions n) P.carrier P.carrier) +
          H.comp (LinearMap.snd (functions n) P.carrier P.carrier)).comp
            (LinearMap.snd (functions n) P.carrier (P.carrier × P.carrier))
      map_rep := fun h (a, b, c) =>
        show f.linear (P.rep h a) + (g.linear (P.rep h b) + H ((h.2.2.2 : ℂ) • P.rep h c)) =
          P'.rep h (f.linear a + (g.linear b + H c)) by
        rw [map_add, map_add, f.map_rep, g.map_rep, LinearMap.map_smul_of_tower, hrep]
      map_sign := fun (a, b, c) =>
        show f.linear (P.sign a) + (g.linear (P.sign b) + H (-P.sign c)) =
          P'.sign (f.linear a + (g.linear b + H c)) by
        rw [map_add, map_add, f.map_sign, g.map_sign, map_neg, hsign]
      map_differential := fun (a, b, c) =>
        show f.linear (P.differential a + c) +
            (g.linear (P.differential b - c) + H (-P.differential c)) =
          P'.differential (f.linear a + (g.linear b + H c)) by
        simp only [map_add, map_sub, map_neg, f.map_differential, g.map_differential]
        rw [sub_eq_iff_eq_add.1 (hcomm c)]
        abel }
  have : IsIso ((stableQuasiIsos n).Q.map P.cylinderProj) :=
    (stableQuasiIsos n).Q_inverts _ (stableQuasiIsos_cylinderProj P)
  have h : (stableQuasiIsos n).Q.map P.cylinderInl = (stableQuasiIsos n).Q.map P.cylinderInr := by
    rw [← cancel_mono ((stableQuasiIsos n).Q.map P.cylinderProj), ← Functor.map_comp,
      ← Functor.map_comp, cylinderInl_proj, cylinderInr_proj]
  have hf : P.cylinderInl ≫ Φ = f :=
    Hom.ext (LinearMap.ext fun m => show f.linear m + (g.linear 0 + H 0) = f.linear m by simp)
  have hg : P.cylinderInr ≫ Φ = g :=
    Hom.ext (LinearMap.ext fun m => show f.linear 0 + (g.linear m + H 0) = g.linear m by simp)
  rw [← hf, ← hg, Functor.map_comp, Functor.map_comp, h]

end OblomkovRozansky.PeriodicComplex
