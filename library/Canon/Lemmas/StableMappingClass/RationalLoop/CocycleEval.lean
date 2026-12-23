import Canon.Lemmas.StableMappingClass.RationalLoop.Models
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ChainClass

/-!
# Rational cocycles and functionals on homology

Over a field every functional on homology is the evaluation of a cocycle, and a cocycle vanishing
on cycles is a coboundary. A cocycle is a map to the model; sums go to sums and cohomologous
cocycles to homotopic maps.

## Main definitions

* `StableMappingClass.RationalLoop.cochainEval`: a cochain as a functional on chains.
* `StableMappingClass.RationalLoop.modelMap`: the map to the model of a cocycle.

## Main results

* `StableMappingClass.RationalLoop.exists_cochainEval_eq`: cocycles of functionals.
* `StableMappingClass.RationalLoop.exists_coboundary_eq`: cocycles vanishing on cycles.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {L X : SSet.{0}} {n : ℕ}

/-- A cochain as a functional on chains. -/
def cochainEval (c : X _⦋n⦌ → ℚ) : (freeS.obj X).obj (op ⦋n⦌) →ₗ[ℚ] ℚ :=
  (ModuleCat.freeDesc (M := ModuleCat.of ℚ ℚ) (↾c)).hom

/-- The functional of a cochain at a simplex. -/
theorem cochainEval_simplexElt (c : X _⦋n⦌ → ℚ) (x : X _⦋n⦌) :
    cochainEval c (simplexElt x) = c x :=
  ModuleCat.freeDesc_apply _ x

/-- Functionals on chains agree if they agree on simplices. -/
theorem cochainEval_ext {f g : (freeS.obj X).obj (op ⦋n⦌) →ₗ[ℚ] ℚ}
    (h : ∀ x, f (simplexElt x) = g (simplexElt x)) : f = g :=
  congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g) h)

/-- The functional of a pullback. -/
theorem cochainEval_pullCochain (f : L ⟶ X) (c : X _⦋n⦌ → ℚ) (z : (freeS.obj L).obj (op ⦋n⦌)) :
    cochainEval (SSet.pullCochain f c) z = cochainEval c (((freeS.map f).app _).hom z) :=
  LinearMap.congr_fun (g := cochainEval c ∘ₗ ((freeS.map f).app _).hom)
    (cochainEval_ext fun x => (cochainEval_simplexElt _ x).trans
      ((congrArg (cochainEval c) (map_simplexElt f _ x)).trans (cochainEval_simplexElt c _)).symm) z

/-- The functional of a coboundary. -/
theorem cochainEval_coboundary (c : X _⦋n⦌ → ℚ) (z : (freeS.obj X).obj (op ⦋n + 1⦌)) :
    cochainEval (SSet.coboundary c) z = cochainEval c (boundaryMap (freeS.obj X) n z) := by
  refine LinearMap.congr_fun (g := cochainEval c ∘ₗ boundaryMap (freeS.obj X) n)
    (cochainEval_ext fun x => (cochainEval_simplexElt _ x).trans ?_) z
  rw [LinearMap.comp_apply, boundaryMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  refine congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (Eq.symm ?_)
  exact (congrArg (cochainEval c) (map_simplexElt_face X _ x)).trans (cochainEval_simplexElt c _)

/-- Every functional on homology is the evaluation of a cocycle. -/
theorem exists_cochainEval_eq (lam : homol (freeS.obj X) (n + 1) →ₗ[ℚ] ℚ) :
    ∃ c : X _⦋n + 1⦌ → ℚ, SSet.coboundary c = 0 ∧
      ∀ z : cycles (freeS.obj X) n, cochainEval c z.1 = lam (classOf _ n z) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (lam ∘ₗ classOf (freeS.obj X) n)
  let c : X _⦋n + 1⦌ → ℚ := fun x => g (simplexElt x)
  have hc : cochainEval c = g := cochainEval_ext fun x => cochainEval_simplexElt c x
  have hz : ∀ z : cycles (freeS.obj X) n, cochainEval c z.1 = lam (classOf _ n z) := fun z => by
    rw [hc]
    exact LinearMap.congr_fun hg z
  refine ⟨c, funext fun x => ?_, hz⟩
  let z : cycles (freeS.obj X) n := ⟨boundaryMap (freeS.obj X) (n + 1) (simplexElt x),
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((chains (freeS.obj X)).d_comp_d (n + 2) (n + 1) n)) _⟩
  rw [← cochainEval_simplexElt (SSet.coboundary c) x, cochainEval_coboundary]
  refine (hz z).trans ?_
  rw [(classOf_eq_zero_iff z).2 ⟨_, rfl⟩, map_zero]
  rfl

/-- A cocycle that vanishes on cycles is a coboundary. -/
theorem exists_coboundary_eq (c : X _⦋n + 1⦌ → ℚ)
    (h : ∀ z : cycles (freeS.obj X) n, cochainEval c z.1 = 0) :
    ∃ a : X _⦋n⦌ → ℚ, SSet.coboundary a = c := by
  let d := boundaryMap (freeS.obj X) n
  have hle : LinearMap.ker d ≤ LinearMap.ker (cochainEval c) := fun z hz => h ⟨z, hz⟩
  let g₀ : LinearMap.range d →ₗ[ℚ] ℚ :=
    (LinearMap.ker d).liftQ (cochainEval c) hle ∘ₗ d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g₀
  refine ⟨fun x => g (simplexElt x), funext fun x => ?_⟩
  rw [← cochainEval_simplexElt (SSet.coboundary _) x, cochainEval_coboundary,
    show cochainEval (fun y => g (simplexElt y)) = g from
      cochainEval_ext fun y => cochainEval_simplexElt _ y]
  have e := LinearMap.congr_fun hg ⟨d (simplexElt x), LinearMap.mem_range_self d _⟩
  refine e.trans ?_
  show (LinearMap.ker d).liftQ (cochainEval c) hle (d.quotKerEquivRange.symm _) = c x
  rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
    cochainEval_simplexElt]

/-- The cocycles of the simplices as elements of the model. -/
def modelIso (n : ℕ) : SSet.cocycleSpace ℚ n ≅ underlying (cocycleMod n) where
  hom := { app := fun _ => ↾fun c => ⟨c.1, c.2⟩ }
  inv := { app := fun _ => ↾fun c => ⟨c.1, c.2⟩ }

/-- The map to the model of a cocycle. -/
def modelMap (c : X _⦋n⦌ → ℚ) (hc : SSet.coboundary c = 0) : X ⟶ underlying (cocycleMod n) :=
  SSet.cocycleSpace.lift c hc ≫ (modelIso n).hom

/-- The cocycle of a map to the model. -/
def modelCochain (f : X ⟶ underlying (cocycleMod n)) : X _⦋n⦌ → ℚ :=
  SSet.pullCochain (f ≫ (modelIso n).inv) SSet.cocycleSpace.gen

/-- The cocycle of a map to the model is a cocycle. -/
theorem coboundary_modelCochain (f : X ⟶ underlying (cocycleMod n)) :
    SSet.coboundary (modelCochain f) = 0 :=
  SSet.cocycleSpace.coboundary_pullCochain_gen _

/-- The cocycle of the map of a cocycle. -/
theorem modelCochain_modelMap (c : X _⦋n⦌ → ℚ) (hc : SSet.coboundary c = 0) :
    modelCochain (modelMap c hc) = c := by
  rw [modelCochain, modelMap, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    SSet.cocycleSpace.pullCochain_lift]

/-- A map to the model is determined by its cocycle. -/
theorem modelCochain_injective {f g : X ⟶ underlying (cocycleMod n)}
    (h : modelCochain f = modelCochain g) : f = g :=
  (cancel_mono (modelIso n).inv).1 (SSet.cocycleSpace.hom_ext h)

/-- The cocycle of a composite. -/
theorem modelCochain_comp (k : L ⟶ X) (f : X ⟶ underlying (cocycleMod n)) :
    modelCochain (k ≫ f) = SSet.pullCochain k (modelCochain f) := by
  rw [modelCochain, Category.assoc, SSet.pullCochain_comp]
  rfl

/-- The cocycle of a sum. -/
theorem modelCochain_add (f g : X ⟶ underlying (cocycleMod n)) :
    modelCochain (f + g) = modelCochain f + modelCochain g := by
  funext x
  exact congrArg (fun v : (cocycleMod n).obj (op ⦋n⦌) =>
    v.1 (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (add_app f g _ x)

/-- The cocycle of the zero map. -/
theorem modelCochain_zero : modelCochain (0 : X ⟶ underlying (cocycleMod n)) = 0 := rfl

/-- Maps to the model with cohomologous cocycles are homotopic. -/
theorem homotopic_of_coboundary {f g : X ⟶ underlying (cocycleMod (n + 1))} (a : X _⦋n⦌ → ℚ)
    (h : modelCochain g = modelCochain f + SSet.coboundary a) : Homotopic f g := by
  classical
  let mask : (X ⊗ Δ[1]) _⦋n⦌ → ℚ :=
    fun p => if ∀ i : Fin (n + 1), p.2 i = 1 then a p.1 else 0
  let c := SSet.pullCochain (fst X Δ[1]) (modelCochain f) + SSet.coboundary mask
  have hc : SSet.coboundary c = 0 := by
    refine (map_add (SSet.coboundaryHom (A := ℚ) _ (n + 1)) _ _).trans ?_
    show SSet.coboundary _ + SSet.coboundary _ = 0
    rw [SSet.coboundary_pullCochain, coboundary_modelCochain, SSet.coboundary_coboundary]
    exact add_zero _
  have hend : ∀ (k : X ⟶ X ⊗ Δ[1]) (b : X _⦋n⦌ → ℚ), k ≫ fst X Δ[1] = 𝟙 X →
      SSet.pullCochain k mask = b →
      modelCochain (k ≫ modelMap c hc) = modelCochain f + SSet.coboundary b := by
    intro k b hk hb
    rw [modelCochain_comp, modelCochain_modelMap, ← hb, SSet.coboundary_pullCochain]
    refine congrArg (· + SSet.pullCochain k (SSet.coboundary mask)) ?_
    show SSet.pullCochain k (SSet.pullCochain (fst X Δ[1]) (modelCochain f)) = _
    rw [← SSet.pullCochain_comp, hk]
    rfl
  refine Homotopic.of_map (modelMap c hc) (modelCochain_injective ?_) (modelCochain_injective ?_)
  · rw [hend SSet.ι₀ 0 (SSet.ι₀_fst X)
      (funext fun x => if_neg fun e => zero_ne_one (α := Fin 2) (e 0)),
      SSet.coboundary_zero, add_zero]
  · rw [hend SSet.ι₁ a (SSet.ι₁_fst X) (funext fun x => if_pos fun i => rfl), h]

end StableMappingClass.RationalLoop
