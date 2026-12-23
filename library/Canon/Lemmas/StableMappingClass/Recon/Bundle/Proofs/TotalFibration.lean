/-
The bundle of a group acting on a space is a surface fibration.
-/
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.StableMappingClass.Classifying.Homology
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Fibre
import Canon.Lemmas.StableMappingClass.Recon.Bundle.KernelChains
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Proofs.KanFibration

/-!
# The bundle as a surface fibration

The simplices of the bundle over a simplex of the base that has a chosen lift are the singular
simplices of the space, as the action is free.  So the projection is a Kan fibration, and its
fibres are the singular simplices of the space, which have the homology of the fundamental group.
When that has the homology above degree one of a closed surface, detected by a class of the group
of the bundle, the projection is a surface fibration for that class.

## Main results

* `StableMappingClass.Recon.PointAction.fibration_proj`: it is a Kan fibration.
* `StableMappingClass.Recon.PointAction.isSurfaceFibration_proj`: it is a surface fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open StableMappingClass.Classifying
open groupCohomology (iCocycles)

noncomputable section

namespace StableMappingClass

namespace Recon

namespace PointAction

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G}
  {Y : Type} [TopologicalSpace Y] {y₀ : Y} (P : PointAction A y₀)

/-- Over the image of a simplex of `E` every simplex of the bundle is the orbit of exactly one
singular simplex. -/
theorem existsUnique_orbit {d : SimplexCategoryᵒᵖ} (x : E.obj d) (z : P.total.obj d)
    (h : P.proj.app d z = A.proj.app d x) : ∃! σ, P.orbit x σ = z := by
  induction z using Quotient.inductionOn with
  | h z =>
    obtain ⟨a, ha⟩ := (A.orbit d z.1 x).1 h
    refine ⟨P.moveSimplex d a z.2, (P.orbit_eq_iff.2 ⟨a, ha, rfl⟩).symm, fun σ hσ => ?_⟩
    obtain ⟨b, hb, hb'⟩ := P.orbit_eq_iff.1 (hσ.symm : P.orbit z.1 z.2 = P.orbit x σ)
    rw [← hb', A.act_injective (hb.trans ha.symm)]

/-- **The projection is a Kan fibration.** -/
theorem fibration_proj : Fibration P.proj := by
  let sp : TopCat.{0} := TopCat.of Y
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro S T ι hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨x, hx⟩ := A.surjective _ (SSet.yonedaEquiv g)
  let x' : Δ[n + 1] ⟶ E := SSet.yonedaEquiv.symm x
  have hx' : x' ≫ A.proj = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  have hover : ∀ d (z : (Λ[n + 1, i] : SSet.{0}).obj d),
      P.proj.app d (f.app d z) = A.proj.app d (x'.app d z.1) := fun d z => by
    have h := congrArg (fun ψ => ψ.app d z) sq.w
    rw [← hx'] at h
    exact h
  have hu := fun d z => P.existsUnique_orbit _ _ (hover d z)
  let m : (Λ[n + 1, i] : SSet.{0}) ⟶ TopCat.toSSet.obj sp :=
    { app := fun d => ↾fun z => (sp.toSSetObjEquiv d).symm (hu d z).choose
      naturality := fun d d' θ => by
        ext z
        refine (sp.toSSetObjEquiv d').injective ?_
        refine (Equiv.apply_symm_apply _ _).trans ((hu d' _).choose_spec.2 _ ?_).symm
        refine Eq.trans ?_ ((congrArg (P.total.map θ) (hu d z).choose_spec.1).trans
          (NatTrans.naturality_apply f θ z).symm)
        exact congrArg₂ (fun a σ => P.orbit a σ) (NatTrans.naturality_apply x' θ z.1)
          (congrArg (fun τ => τ.comp (simpMap θ))
            (Equiv.apply_symm_apply (sp.toSSetObjEquiv d) (hu d z).choose)) }
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling m
  refine ⟨⟨⟨lift x' σ ≫ P.quot, ?_, ?_⟩⟩⟩
  · ext d z
    refine Eq.trans ?_ (hu d z).choose_spec.1
    refine congrArg (P.orbit _) (Eq.trans (congrArg (sp.toSSetObjEquiv d)
      (congrArg (fun ψ => ψ.app d z) hσ).symm) (Equiv.apply_symm_apply _ _))
  · ext d z
    exact congrArg (fun ψ => ψ.app d z) hx'

/-- The simplices over the image of a vertex are those of the space. -/
theorem exists_eq_image_over (x : E _⦋0⦌) :
    ∃ ψ : TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total ⊗ Δ[0],
      ψ ≫ fst _ _ = P.fibreInclusion x ∧ (∀ j, Function.Injective (ψ.app j)) ∧
        FibreTransfer.over P.proj (A.proj.app _ x) = (⊤ : SSet.Subcomplex _).image ψ := by
  let ψ : TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total ⊗ Δ[0] :=
    lift (P.fibreInclusion x) (SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  have hsub : ∀ (j : SimplexCategoryᵒᵖ) (θ θ' : (Δ[0] : SSet.{0}).obj j), θ = θ' := fun j θ θ' =>
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun t => Subsingleton.elim (α := Fin 1) _ _)))
  have hconst : ∀ (j : SimplexCategoryᵒᵖ) (θ : (Δ[0] : SSet.{0}).obj j),
      A.proj.app j ((SSet.const x : Δ[0] ⟶ E).app j θ) =
        Q.map (SSet.stdSimplex.objEquiv θ).op (A.proj.app _ x) := fun j θ => by
    rw [← NatTrans.naturality_apply A.proj]
    refine congrArg (A.proj.app j) ?_
    show E.map (j.unop.const ⦋0⦌ 0).op x = E.map (SSet.stdSimplex.objEquiv θ).op x
    exact congrArg (fun t : j.unop ⟶ ⦋0⦌ => E.map t.op x) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun t => Subsingleton.elim (α := Fin 1) _ _)))
  refine ⟨ψ, lift_fst _ _, fun j a b h => ?_, ?_⟩
  · apply ((TopCat.of Y).toSSetObjEquiv j).injective
    obtain ⟨c, hc, hc'⟩ := P.orbit_eq_iff.1 (congrArg Prod.fst h)
    refine Eq.trans ?_ hc'
    rw [A.free _ c _ hc]
    exact ContinuousMap.ext fun s => (P.move_one _ _ _).symm
  · refine le_antisymm (fun j s hs => ?_) ?_
    · obtain ⟨σ, hσ, -⟩ := P.existsUnique_orbit ((SSet.const x : Δ[0] ⟶ E).app j s.2) s.1
        (hs.trans (hconst j s.2).symm)
      refine ⟨((TopCat.of Y).toSSetObjEquiv j).symm σ, trivial, Prod.ext ?_ (hsub j _ _)⟩
      exact (congrArg (P.orbit _) (Equiv.apply_symm_apply _ _)).trans hσ
    · rintro j _ ⟨σ, -, rfl⟩
      exact hconst j (SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 (⦋0⦌ : SimplexCategory))) |>.app
        j σ)

/-- The kernel of the class map of the action of the loops is a point. -/
theorem trivialFibrations_kernel_action [PathConnectedSpace Y] :
    SSet.trivialFibrations (toUnit (PathCover.action y₀).kernel) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  have hsub : ∀ d (u v : (PathCover.action y₀).kernel.obj d), u = v := fun d u v =>
    Subtype.ext (u.2.trans v.2.symm)
  refine ⟨SSet.yonedaEquiv.symm ⟨1, map_one _⟩, ?_⟩
  ext d z
  exact hsub d _ _

variable [PathConnectedSpace Y]

/-- **The projection of the bundle is a surface fibration** for a class of the group of the
bundle that detects the homology of degree two of the fundamental group of a surface. -/
theorem isSurfaceFibration_proj {k : Type} [Field k]
    (hY : SSet.trivialFibrations (toUnit (PathCover y₀)))
    {f : P.total ⟶ barSSet P.bundleGroup} (hf : P.lifted.freeQuotient.IsClassifying f)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology
      (Rep.trivial k (SemidirectProduct.rightHom : P.bundleGroup →* G).ker k) i))
    (e₂ : groupHomology
      (Rep.trivial k (SemidirectProduct.rightHom : P.bundleGroup →* G).ker k) 2 ≃ₗ[k] k)
    (e : groupCohomology.cocycles (Rep.trivial k P.bundleGroup k) 2)
    (he : ∃ z, fibreBoundary (SemidirectProduct.rightHom : P.bundleGroup →* G) 1 z = 0 ∧
      chainEval (iCocycles (Rep.trivial k P.bundleGroup k) 2 e) z ≠ 0) :
    FibreTransfer.IsSurfaceFibration P.proj
      (SSet.pullCochain f (barCochain k 2 (iCocycles (Rep.trivial k P.bundleGroup k) 2 e))) := by
  let b := barCochain k 2 (iCocycles (Rep.trivial k P.bundleGroup k) 2 e)
  have hb : SSet.coboundary b = 0 := mem_cocycles.1 (barCocycle 2 e).2
  have := P.fibration_proj
  obtain ⟨h, hh, hh'⟩ :=
    (PathCover.action y₀).exists_classifyingMap hY trivialFibrations_kernel_action
  have hiso := isHomologyIso_of_trivialFibrations k hh'
  have hback : ∀ (x : E _⦋0⦌) {ψ : TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total ⊗ Δ[0]},
      (∀ j, Function.Injective (ψ.app j)) →
      FibreTransfer.over P.proj (A.proj.app _ x) = (⊤ : SSet.Subcomplex _).image ψ →
      ∀ {j : ℕ}, ∀ c ∈ supp (k := k) (FibreTransfer.over P.proj (A.proj.app _ x)) (j + 1),
        chainBoundary j c = 0 → ∃ z, chainBoundary j z = 0 ∧ chainMap ψ (j + 1) z = c := by
    intro x ψ hinj hov j c hc hcyc
    obtain ⟨z, -, rfl⟩ := exists_chainMap_eq ψ ⊤ (hov ▸ hc)
    refine ⟨z, Finsupp.mapDomain_injective (hinj _) ?_, rfl⟩
    change chainMap ψ j _ = chainMap ψ j 0
    rw [chainMap_chainBoundary, hcyc, map_zero]
  have hval : ∀ (x : E _⦋0⦌) {ψ : TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total ⊗ Δ[0]},
      ψ ≫ fst _ _ = P.fibreInclusion x → ∀ z, chainBoundary 1 z = 0 →
      Finsupp.linearCombination k (FibreTransfer.lift (SSet.pullCochain f b)) (chainMap ψ 2 z) =
        Finsupp.linearCombination k (SSet.pullCochain (barMap SemidirectProduct.inl) b)
          (chainMap h 2 z) := by
    intro x ψ hψ z hz
    obtain ⟨H⟩ := P.nonempty_homotopy_fibre x hh hf
    obtain ⟨a, ha⟩ := isCoboundary_pull_sub H hb
    have e₁ : Finsupp.linearCombination k (FibreTransfer.lift (SSet.pullCochain f b))
        (chainMap ψ 2 z) =
          Finsupp.linearCombination k (SSet.pullCochain (P.fibreInclusion x ≫ f) b) z := by
      rw [← linearCombination_pullCochain, ← hψ]
      rfl
    have e₂ : Finsupp.linearCombination k (SSet.pullCochain (barMap SemidirectProduct.inl) b)
        (chainMap h 2 z) = Finsupp.linearCombination k
          (SSet.pullCochain (h ≫ barMap SemidirectProduct.inl) b) z := by
      rw [← linearCombination_pullCochain]
      rfl
    have e0 : Finsupp.linearCombination k (SSet.coboundary a) z = 0 := by
      rw [linearCombination_coboundary, hz, map_zero]
    rw [ha] at e0
    rw [e₁, e₂, ← sub_eq_zero, ← e0]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib]
  refine FibreTransfer.isSurfaceFibration_of_fibration
    (by rw [SSet.coboundary_pullCochain, hb]; rfl) (fun v {j} c hc hcyc => ?_)
    (fun v c hc hcyc h0 => ?_) fun v => ?_
  all_goals obtain ⟨x, rfl⟩ := A.surjective _ v
  all_goals obtain ⟨ψ, hψ, hinj, hov⟩ := P.exists_eq_image_over x
  · obtain ⟨z, hz, rfl⟩ := hback x hinj hov c hc hcyc
    obtain ⟨w, hw⟩ := FibreTransfer.exists_chainBoundary_eq_of_cycle hvan
      (z := chainMap h (j + 3) z) (by rw [← chainMap_chainBoundary, hz, map_zero])
    obtain ⟨w', rfl⟩ := hiso.2 _ z (isCycle_succ_iff.2 hz) w hw.symm
    exact ⟨chainMap ψ (j + 4) w', FibreTransfer.chainMap_mem_supp ψ
      (fun s _ => hov ▸ ⟨s, trivial, rfl⟩) (A := ⊤) (fun _ _ => trivial),
      (chainMap_chainBoundary _ _ _).symm⟩
  · obtain ⟨z, hz, rfl⟩ := hback x hinj hov c hc hcyc
    obtain ⟨w, hw⟩ := FibreTransfer.exists_chainBoundary_eq_of_value_zero e₂ e he
      (z := chainMap h 2 z) (by rw [← chainMap_chainBoundary, hz, map_zero])
      ((hval x hψ z hz).symm.trans h0)
    obtain ⟨w', rfl⟩ := hiso.2 _ z (isCycle_succ_iff.2 hz) w hw.symm
    exact ⟨chainMap ψ 3 w', FibreTransfer.chainMap_mem_supp ψ
      (fun s _ => hov ▸ ⟨s, trivial, rfl⟩) (A := ⊤) (fun _ _ => trivial),
      (chainMap_chainBoundary _ _ _).symm⟩
  · obtain ⟨y, hy, hy1⟩ := FibreTransfer.exists_cycle_value_one e he
    obtain ⟨z, hz, d, hd⟩ := hiso.1 2 y (isCycle_succ_iff.2 hy)
    refine ⟨chainMap ψ 2 z, FibreTransfer.chainMap_mem_supp ψ
      (fun s _ => hov ▸ ⟨s, trivial, rfl⟩) (A := ⊤) (fun _ _ => trivial),
      by rw [← chainMap_chainBoundary, isCycle_succ_iff.1 hz, map_zero], ?_⟩
    rw [hval x hψ z (isCycle_succ_iff.1 hz),
      show chainMap h 2 z = y - chainBoundary 2 d by rw [← hd, sub_sub_cancel], map_sub, hy1,
      ← linearCombination_coboundary, SSet.coboundary_pullCochain, hb,
      show SSet.pullCochain (barMap SemidirectProduct.inl) (0 : (barSSet P.bundleGroup) _⦋_⦌ → k)
        = 0 from rfl, Finsupp.linearCombination_zero, LinearMap.zero_apply, sub_zero]

end PointAction

end Recon

end StableMappingClass
