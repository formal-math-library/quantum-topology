import Canon.Lemmas.StableMappingClass.Recon.Transfer.Proofs.KanFibration
import Canon.Lemmas.StableMappingClass.Recon.Transfer.SingularFibration

/-!
# Serre fibrations with surface fibres

The simplices over a vertex of the singular simplicial set of the base are the singular simplices
of the fibre. So a Serre fibration whose fibres have, above degree one, the singular homology of an
oriented closed surface, detected by one class of degree two of the total space, gives a surface
fibration of singular simplicial sets.

## Main results

* `StableMappingClass.FibreTransfer.isSurfaceFibration_toSSet_map`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram.Descent

noncomputable section

namespace StableMappingClass.FibreTransfer

open TopCat (toSSet)

variable {k : Type u} [Field k] {E B : TopCat.{u}}

/-- The inclusion of the fibre over a point. -/
abbrev fibreInclusion (p : E ⟶ B) (b : B) : TopCat.of (p.hom ⁻¹' {b}) ⟶ E :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular simplices over a vertex are those of the fibre over its point. -/
theorem exists_eq_image_over (p : E ⟶ B) (v : (toSSet.obj B) _⦋0⦌) :
    ∃ (b : B) (φ : toSSet.obj (TopCat.of (p.hom ⁻¹' {b})) ⟶ toSSet.obj E ⊗ Δ[0]),
      φ ≫ fst _ _ = toSSet.map (fibreInclusion p b) ∧
        (∀ j, Function.Injective (φ.app j)) ∧
          FibreTransfer.over (toSSet.map p) v = (⊤ : SSet.Subcomplex _).image φ := by
  let b := B.toSSetObjEquiv (op ⦋0⦌) v default
  let φ : toSSet.obj (TopCat.of (p.hom ⁻¹' {b})) ⟶ toSSet.obj E ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (toSSet.map (fibreInclusion p b))
      (SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  have hsub : ∀ (j : SimplexCategoryᵒᵖ) (θ θ' : (Δ[0] : SSet.{u}).obj j), θ = θ' := fun j θ θ' =>
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x => Subsingleton.elim (α := Fin 1) _ _)))
  have hconst : ∀ (j : SimplexCategoryᵒᵖ) (θ : (Δ[0] : SSet.{u}).obj j) t,
      B.toSSetObjEquiv j ((toSSet.obj B).map (SSet.stdSimplex.objEquiv θ).op v) t = b := by
    intro j θ t
    induction j using Opposite.rec with | _ j => ?_
    refine (TopCat.toSSetObjEquiv_naturality_apply _ v t).trans ?_
    exact congrArg (B.toSSetObjEquiv (op ⦋0⦌) v) (Subsingleton.elim _ _)
  refine ⟨b, φ, CartesianMonoidalCategory.lift_fst _ _, fun j x y h => ?_, ?_⟩
  · apply (TopCat.toSSetObjEquiv _ j).injective
    ext t
    exact congrArg (fun z => E.toSSetObjEquiv j z.1 t) h
  · refine le_antisymm (fun j s hs => ?_) ?_
    · have hmem : ∀ t, E.toSSetObjEquiv j s.1 t ∈ p.hom ⁻¹' {b} := fun t => by
        have h := congrArg (fun z => B.toSSetObjEquiv j z t) hs
        exact h.trans (hconst j s.2 t)
      refine ⟨(TopCat.toSSetObjEquiv _ j).symm ⟨fun t => ⟨_, hmem t⟩,
        (E.toSSetObjEquiv j s.1).continuous.subtype_mk _⟩, trivial, Prod.ext ?_ (hsub j _ _)⟩
      apply (E.toSSetObjEquiv j).injective
      ext t
      rfl
    · rintro j _ ⟨x, -, rfl⟩
      change (toSSet.map p).app j ((toSSet.map (fibreInclusion p b)).app j x) = _
      apply (B.toSSetObjEquiv j).injective
      ext t
      exact (TopCat.toSSetObjEquiv _ j x t).2.trans (hconst j _ t).symm

/-- **A Serre fibration with surface fibres gives a surface fibration**: in every fibre the
singular cycles of degree at least three bound, those of degree two bound when the class `e` has
value zero on them, and some has the value one. -/
theorem isSurfaceFibration_toSSet_map (p : E ⟶ B)
    (hp : DeltaGeneratedQuillen.IsSerreFibration p.hom) {e : (toSSet.obj E) _⦋2⦌ → k}
    (he : SSet.coboundary e = 0)
    (hfill : ∀ (b : B) {j : ℕ}
      (z : Chains k (toSSet.obj (TopCat.of (p.hom ⁻¹' {b}))) (j + 3)),
      chainBoundary (j + 2) z = 0 → ∃ w, chainBoundary (j + 3) w = z)
    (htwo : ∀ (b : B) (z : Chains k (toSSet.obj (TopCat.of (p.hom ⁻¹' {b}))) 2),
      chainBoundary 1 z = 0 →
      Finsupp.linearCombination k (SSet.pullCochain (toSSet.map (fibreInclusion p b)) e) z = 0 →
        ∃ w, chainBoundary 2 w = z)
    (hone : ∀ b : B, ∃ z : Chains k (toSSet.obj (TopCat.of (p.hom ⁻¹' {b}))) 2,
      chainBoundary 1 z = 0 ∧
        Finsupp.linearCombination k (SSet.pullCochain (toSSet.map (fibreInclusion p b)) e) z = 1) :
    IsSurfaceFibration (toSSet.map p) e := by
  have := fibration_toSSet_map p hp
  have hback : ∀ {v : (toSSet.obj B) _⦋0⦌} {b : B}
      {φ : toSSet.obj (TopCat.of (p.hom ⁻¹' {b})) ⟶ toSSet.obj E ⊗ Δ[0]},
      (∀ j, Function.Injective (φ.app j)) →
      FibreTransfer.over (toSSet.map p) v = (⊤ : SSet.Subcomplex _).image φ →
      ∀ {j : ℕ}, ∀ c ∈ supp (k := k) (FibreTransfer.over (toSSet.map p) v) (j + 1),
        chainBoundary j c = 0 →
        ∃ z, chainBoundary j z = 0 ∧ chainMap φ (j + 1) z = c := by
    intro v b φ hinj hov j c hc hcyc
    obtain ⟨z, -, rfl⟩ := exists_chainMap_eq φ ⊤ (hov ▸ hc)
    refine ⟨z, Finsupp.mapDomain_injective (hinj _) ?_, rfl⟩
    change chainMap φ j _ = chainMap φ j 0
    rw [chainMap_chainBoundary, hcyc, map_zero]
  have hval : ∀ {v : B} {φ : toSSet.obj (TopCat.of (p.hom ⁻¹' {v})) ⟶ toSSet.obj E ⊗ Δ[0]},
      φ ≫ fst _ _ = toSSet.map (fibreInclusion p v) →
      ∀ z, Finsupp.linearCombination k (lift e) (chainMap φ 2 z) =
        Finsupp.linearCombination k (SSet.pullCochain (toSSet.map (fibreInclusion p v)) e) z := by
    intro v φ hφ z
    rw [← linearCombination_pullCochain, ← hφ]
    rfl
  refine isSurfaceFibration_of_fibration he (fun v {j} c hc hcyc => ?_) (fun v c hc hcyc h0 => ?_)
    fun v => ?_
  all_goals obtain ⟨b, φ, hφ, hinj, hov⟩ := exists_eq_image_over p v
  · obtain ⟨z, hz, rfl⟩ := hback hinj hov c hc hcyc
    obtain ⟨w, rfl⟩ := hfill b z hz
    exact ⟨chainMap φ (j + 4) w, chainMap_mem_supp φ (fun s _ => hov ▸ ⟨s, trivial, rfl⟩)
      (A := ⊤) (fun _ _ => trivial), (chainMap_chainBoundary _ _ _).symm⟩
  · obtain ⟨z, hz, rfl⟩ := hback hinj hov c hc hcyc
    obtain ⟨w, rfl⟩ := htwo b z hz ((hval hφ z).symm.trans h0)
    exact ⟨chainMap φ 3 w, chainMap_mem_supp φ (fun s _ => hov ▸ ⟨s, trivial, rfl⟩)
      (A := ⊤) (fun _ _ => trivial), (chainMap_chainBoundary _ _ _).symm⟩
  · obtain ⟨z, hz, hz1⟩ := hone b
    exact ⟨chainMap φ 2 z, chainMap_mem_supp φ (fun s _ => hov ▸ ⟨s, trivial, rfl⟩)
      (A := ⊤) (fun _ _ => trivial), by rw [← chainMap_chainBoundary, hz, map_zero],
      (hval hφ z).trans hz1⟩

end StableMappingClass.FibreTransfer
