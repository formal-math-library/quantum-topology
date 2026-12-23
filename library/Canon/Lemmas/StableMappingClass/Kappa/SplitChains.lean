/-
The surface with boundary over a group acting through the stabiliser of the word.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup
import Canon.Lemmas.StableMappingClass.Kappa.BoundaryTransfer
import Canon.Lemmas.StableMappingClass.Kappa.CommutatorFilling
import Canon.Lemmas.StableMappingClass.Kappa.FormPotential
import Canon.Lemmas.StableMappingClass.Kappa.PointedModel

/-!
# The split bundle

An action of `G` through the stabiliser of the word gives the extensions `FreeOver ρ` by the free
group and `SurfaceBundle (closedAction ρ)` by the closed surface group, with the boundary loop
`ℤ × G`.  Boundary chains exist, and the form has the value `2 g` on the filling of the loop.

## Main definitions and results

* `StableMappingClass.Kappa.FreeOver`, `closedAction`, `toClosed`, `loopHom`, `formCochain`.
* `StableMappingClass.Kappa.exists_splitChains`, `pullCochain_fill_form`.
-/

open CategoryTheory Finsupp Rep groupCohomology
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer form expo)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ} {G : Type} [Group G] (ρ : G →* wordStabilizer g)

/-- The extension of `G` by the free group. -/
abbrev FreeOver : Type :=
  SemidirectProduct (FreeGroup (Fin g ⊕ Fin g)) G ((wordStabilizer g).subtype.comp ρ)

/-- The action on the closed surface group. -/
abbrev closedAction : G →* pointedGroup g := (pointedAct g).rangeRestrict.comp ρ

/-- The map to the bundle of closed surfaces. -/
def toClosed : FreeOver ρ →* SurfaceBundle (closedAction ρ) :=
  SemidirectProduct.map (PresentedGroup.mk {surfaceRelator g}) (MonoidHom.id G) fun γ =>
    MonoidHom.ext fun v => (pointedAct_mk (ρ γ) v).symm

/-- The map to the universal extension. -/
def toFreeBundle : FreeOver ρ →* FreeBundle g :=
  SemidirectProduct.map (MonoidHom.id _) ρ fun _ => MonoidHom.ext fun _ => rfl

@[simp] theorem toFreeBundle_left (x : FreeOver ρ) : (toFreeBundle ρ x).left = x.left := rfl

@[simp] theorem toFreeBundle_right (x : FreeOver ρ) : (toFreeBundle ρ x).right = ρ x.right := rfl

/-- The boundary loop. -/
def loopHom : Multiplicative ℤ × G →* FreeOver ρ :=
  MonoidHom.mk' (fun x => ⟨surfaceRelator g ^ x.1.toAdd, x.2⟩) fun x y => by
    have h : (ρ x.2 : MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) = surfaceRelator g :=
      (ρ x.2).2
    refine SemidirectProduct.ext ?_ rfl
    change surfaceRelator g ^ (x.1.toAdd + y.1.toAdd) = surfaceRelator g ^ x.1.toAdd *
      (ρ x.2 : MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g ^ y.1.toAdd)
    rw [map_zpow, h, zpow_add]

/-- The intersection form as a two-cochain. -/
def formCochain (x : Fin 2 → FreeOver ρ) : ℚ :=
  (form (expo (x 0).left)
    (expo ((ρ (x 0).right : MulAut (FreeGroup (Fin g ⊕ Fin g))) (x 1).left)) : ℤ)

/-- The form vanishes on the boundary loop. -/
theorem formCochain_loopHom (x : Fin 2 → Multiplicative ℤ × G) :
    formCochain ρ (loopHom ρ ∘ x) = 0 := by
  have h : ∀ n : ℤ, expo (surfaceRelator g ^ n) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Surface.Johnson.expo_mul, ih, expo_surfaceRelator, add_zero]
    | pred i ih => rw [zpow_sub_one, Surface.Johnson.expo_mul, ih, Surface.Johnson.expo_inv,
        expo_surfaceRelator, neg_zero, add_zero]
  change ((form (expo (surfaceRelator g ^ (x 0).1.toAdd)) _ : ℤ) : ℚ) = 0
  rw [h, map_zero, LinearMap.zero_apply, Int.cast_zero]

/-- The projection of the boundary loop. -/
theorem rightHom_comp_loopHom :
    SemidirectProduct.rightHom.comp (loopHom ρ) = MonoidHom.snd (Multiplicative ℤ) G :=
  rfl

/-- The map to the bundle lies over `G`. -/
theorem rightHom_comp_toClosed :
    SemidirectProduct.rightHom.comp (toClosed ρ) = SemidirectProduct.rightHom :=
  rfl

/-- The boundary loop closes in the section. -/
theorem toClosed_comp_loopHom :
    (toClosed ρ).comp (loopHom ρ) =
      SemidirectProduct.inr.comp (MonoidHom.snd (Multiplicative ℤ) G) := by
  refine MonoidHom.ext fun x => SemidirectProduct.ext ?_ rfl
  change PresentedGroup.mk {surfaceRelator g} (surfaceRelator g ^ x.1.toAdd) = 1
  rw [map_zpow, PresentedGroup.one_of_mem (Set.mem_singleton _), one_zpow]

/-- The kernel of an extension by a free group has no homology above degree one. -/
theorem isZero_groupHomology_ker_rightHom {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero (groupHomology
      (Rep.trivial ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G).ker ℚ) i) :=
  isZero_groupHomology_freeGroup ℚ ((MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)) hi

/-- The kernel of the projection of the loop is infinite cyclic. -/
theorem isZero_groupHomology_ker_snd {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero (groupHomology
      (Rep.trivial ℚ (MonoidHom.snd (Multiplicative ℤ) G).ker ℚ) i) := by
  refine isZero_groupHomology_freeGroup ℚ (ι := Unit)
    ((FreeGroup.mulEquivIntOfUnique).trans
      (((MonoidHom.ofInjective (f := MonoidHom.inl (Multiplicative ℤ) G)
        fun _ _ h => congrArg Prod.fst h)).trans (MulEquiv.subgroupCongr ?_))) hi
  ext x
  exact ⟨fun ⟨n, hn⟩ => hn ▸ rfl, fun h => ⟨x.1, Prod.ext rfl (MonoidHom.mem_ker.1 h).symm⟩⟩

/-- The kernel of the identity has no homology. -/
theorem isZero_groupHomology_ker_id (G : Type) [Group G] {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero (groupHomology (Rep.trivial ℚ (MonoidHom.id G).ker ℚ) i) :=
  isZero_groupHomology_freeGroup ℚ (ι := PEmpty)
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun x => Subtype.ext x.2.symm
      map_mul' := fun _ _ => (mul_one 1).symm } hi

/-- The surface word bounds in the kernel. -/
theorem exists_boundary_loop :
    ∃ b, (inducedBarD ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G) 1).hom b =
      single ![SemidirectProduct.inl (surfaceRelator g)] (.single 1 1) ∧
        evalChain (formCochain ρ) b = 2 * (g : ℚ) := by
  obtain ⟨q, hq, hqR⟩ := exists_formPotential g
  obtain ⟨b, hb, hv⟩ := exists_filling_eval (k := ℚ)
    (p := (SemidirectProduct.rightHom : FreeOver ρ →* G)) (ι := SemidirectProduct.inl)
    (fun a => SemidirectProduct.rightHom_inl a) (e := formCochain ρ) (q := fun a => (q a : ℚ))
    (fun a b => by simp [formCochain, hq a b]) (w := surfaceRelator g)
    (surfaceRelator_mem_commutator g)
  exact ⟨b, hb, hv.trans (by rw [hqR]; push_cast; ring)⟩

/-- The loop at its generator. -/
theorem loopHom_generator :
    loopHom ρ (Multiplicative.ofAdd 1, 1) = SemidirectProduct.inl (surfaceRelator g) :=
  SemidirectProduct.ext (zpow_one _) rfl

/-- **Boundary chains of the split bundle exist.** -/
theorem exists_splitChains :
    ∃ B : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G)
        (MonoidHom.snd (Multiplicative ℤ) G) (loopHom ρ),
      ∀ x, (B.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1) := by
  obtain ⟨b, hb, -⟩ := exists_boundary_loop ρ
  exact exists_boundaryChains SemidirectProduct.rightHom_surjective
    (fun i hi => isZero_groupHomology_ker_rightHom ρ hi)
    (fun i hi => isZero_groupHomology_ker_id G hi) (fun x => ⟨(1, x), rfl⟩)
    (fun i hi => isZero_groupHomology_ker_snd hi) (rightHom_comp_loopHom ρ) rfl
    (fun e => Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm))
    ⟨b, hb.trans (by rw [loopHom_generator])⟩

/-- **The form on the filling of the loop** has the value `2 g`, if it is a cocycle. -/
theorem pullCochain_fill_form
    {B : BoundaryChains ℚ (SemidirectProduct.rightHom : FreeOver ρ →* G)
        (MonoidHom.snd (Multiplicative ℤ) G) (loopHom ρ)}
    (hB : ∀ x, (B.loop 0).hom (gen ℚ x) = single ![(Multiplicative.ofAdd 1, 1)] (.single 1 1))
    (hd : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2 (formCochain ρ) = 0)
    (x : Fin 0 → G) : pullCochain (B.fill 0) (formCochain ρ) x = 2 * (g : ℚ) := by
  obtain ⟨b, hb, hv⟩ := exists_boundary_loop ρ
  refine (evalChain_eq_of_boundary SemidirectProduct.rightHom_surjective
    (isZero_groupHomology_ker_rightHom ρ le_rfl) hd ?_).trans hv
  refine Eq.trans ?_ hb.symm
  refine (congrArg (fun φ : Rep.free ℚ G (Fin 0 → G) ⟶ Rep.free ℚ G (Fin 1 → FreeOver ρ) =>
    φ.hom (gen ℚ x)) B.fill_zero).trans ?_
  change (inducedBarMap ℚ (loopHom ρ) 1).hom ((B.loop 0).hom (gen ℚ x)) = _
  rw [hB, inducedBarMap_single, ← loopHom_generator]
  congr 1
  funext i
  fin_cases i
  rfl

end StableMappingClass.Kappa
