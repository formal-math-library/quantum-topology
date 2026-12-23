import Canon.Lemmas.Knot.ConormalR3.LoopsNear
import Canon.Lemmas.Topology.SectionSheaf.CoverMap

/-!
# A section of a locally constant sheaf and the loops in its domain

Let `A` be a sheaf of modules that is locally constant off a closed subset `K`, and `Z` a simply
connected covering space of the complement of `K`. A section of `A` over an open set `V` gives a map
from the sheaf of `Z` to `A`, which does not change under the monodromy of loops in `V`.

## Main results

* `TopCat.Sheaf.Microlocal.exists_hom_of_section`
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite FundamentalGroup

namespace TopCat.Sheaf.Microlocal

variable {M : TopCat.{u}} {K : Set M} {Z : Type u} [TopologicalSpace Z] {p : Z → ↥Kᶜ} {k : Type u}
  [Ring k] {A : TopCat.Sheaf (ModuleCat.{u} k) M}

/-- Along a loop in the domain of a section, a map to a locally constant sheaf that agrees with the
section at a point agrees with it at the end of the lift of the loop. -/
theorem map_monodromy_eq_germ (hK : IsClosed K) (hp : IsCoveringMap p)
    (hA : IsLocallyConstantOn A Kᶜ) (φ : sectionSheaf k (coverMap hp) ⟶ A) {V : Opens M}
    (s : A.presheaf.obj (op V)) {y : ↥Kᶜ} (hy : y.1 ∈ V) (γ : Path y y) (hγ : ∀ t, (γ t).1 ∈ V)
    (z : p ⁻¹' {y}) (h : (moduleStalk k y.1).map φ (sectionGerm (isLocalHomeomorph_coverMap hK hp)
      y.1 (coverFibre hp z)) = A.presheaf.germ V y.1 hy s) :
    (moduleStalk k y.1).map φ (sectionGerm (isLocalHomeomorph_coverMap hK hp) y.1
      (coverFibre hp (hp.monodromy (.mk γ) z))) = A.presheaf.germ V y.1 hy s := by
  have h0 : γ 0 = p z := γ.source.trans z.2.symm
  have hl (t) : p (hp.liftPath γ z.1 h0 t) = γ t := congrFun (hp.liftPath_lifts γ z.1 h0) t
  let Γ : Path z.1 (hp.monodromy (.mk γ) z).1 := ⟨hp.liftPath γ z.1 h0, hp.liftPath_zero .., rfl⟩
  have key {x x' : M} (a : coverMap hp ⁻¹' {x}) (b : coverMap hp ⁻¹' {x'}) (δ : Path a.1 b.1)
      (hδ : ∀ t, coverMap hp (δ t) ∈ V) (hx : x ∈ V) (hx' : x' ∈ V)
      (h : (moduleStalk k x).map φ (sectionGerm (isLocalHomeomorph_coverMap hK hp) x a) =
        A.presheaf.germ V x hx s) :
      (moduleStalk k x').map φ (sectionGerm (isLocalHomeomorph_coverMap hK hp) x' b) =
        A.presheaf.germ V x' hx' s := by
    obtain ⟨a, rfl⟩ := a
    obtain ⟨b, rfl⟩ := b
    exact map_sectionGerm_eq_germ _ hA φ s δ hδ (fun t => (p (δ t)).2) hx hx' h
  exact key (coverFibre hp z) (coverFibre hp (hp.monodromy (.mk γ) z)) Γ
    (fun t => (congrArg (fun x : ↥Kᶜ => x.1 ∈ V) (hl t)).mpr (hγ t)) hy hy h

/-- A section over `V` with a germ that is not zero gives a map from the sheaf of a simply connected
covering space that does not change under the monodromy of loops in `V`. -/
theorem exists_hom_of_section [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hK : IsClosed K) (hp : IsCoveringMap p) (hA : IsLocallyConstantOn A Kᶜ) {V : Opens M}
    (s : A.presheaf.obj (op V)) {m : ↥Kᶜ} (z₀ : p ⁻¹' {m}) {y : ↥Kᶜ} (hy : y.1 ∈ V)
    (hs : A.presheaf.germ V y.1 hy s ≠ 0) (c : Path y m) :
    ∃ ψ : sectionSheaf k (coverMap hp) ⟶ A, ψ ≠ 0 ∧ ∀ g ∈ loopsIn (Subtype.val ⁻¹' (V : Set M)) c,
      (moduleStalk k m.1).map ψ (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
          (coverFibre hp (hp.monodromy g z₀))) =
        (moduleStalk k m.1).map ψ (sectionGerm (isLocalHomeomorph_coverMap hK hp) m.1
          (coverFibre hp z₀)) := by
  have hf := isLocalHomeomorph_coverMap hK hp
  obtain ⟨z, rfl⟩ : ∃ z : p ⁻¹' {y}, hp.monodromy (.mk c) z = z₀ := by
    refine ⟨hp.monodromy (.mk c.symm) z₀, ?_⟩
    rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl, id]
  obtain ⟨ψ, hψ⟩ := (bijective_coverMap_hom (k := k) hK hp hA z).2 (A.presheaf.germ V y.1 hy s)
  beta_reduce at hψ
  refine ⟨ψ, fun h => hs ?_, ?_⟩
  · rw [← hψ, h, Functor.map_zero]
    rfl
  rintro _ ⟨γ, hγ, rfl⟩
  have hb := map_monodromy_eq_germ hK hp hA ψ s hy γ hγ z hψ
  obtain ⟨D, hD, hD₀⟩ := hp.exists_homeomorph_of_simplyConnected hp z.1 (hp.monodromy (.mk γ) z).1
    (z.2.trans (hp.monodromy (.mk γ) z).2.symm)
  have hDp (a : Z) : p (D a) = p a := congrFun hD a
  obtain ⟨δ, hδ⟩ := exists_sectionSheaf_hom (k := k) hf hf D fun a => congrArg Subtype.val (hDp a)
  have h1 : δ ≫ ψ = ψ := by
    refine (bijective_coverMap_hom (k := k) hK hp hA z).1 ?_
    beta_reduce
    rw [Functor.map_comp, ModuleCat.comp_apply, hδ, hψ, ← hb]
    exact congrArg _ (congrArg _ (Subtype.ext hD₀))
  conv_rhs => rw [← h1]
  rw [Functor.map_comp, ModuleCat.comp_apply, hδ]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  change (hp.monodromy ((Path.Homotopic.Quotient.mk c).symm.trans
    ((Path.Homotopic.Quotient.mk γ).trans (.mk c))) (hp.monodromy (.mk c) z) : Z) =
      D (hp.monodromy (.mk c) z)
  rw [hp.map_monodromy hp D.continuous hDp, hp.monodromy_trans_apply, hp.monodromy_trans_apply,
    ← hp.monodromy_trans_apply (.mk c), Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl, id]
  exact congrArg (fun a => (hp.monodromy (.mk c) a).1) (Subtype.ext hD₀.symm)

end TopCat.Sheaf.Microlocal
