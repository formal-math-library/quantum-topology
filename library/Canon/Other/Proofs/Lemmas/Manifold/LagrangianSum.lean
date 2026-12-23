import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties

/-!
# Lagrangian subspaces of disjoint unions of surfaces

A pair of classes of the parts is the restriction of a class of a disjoint union, so the classes
restricting into two given Lagrangians form a Lagrangian; the empty surface has only one subspace.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A class is determined by any cochain that represents it. -/
theorem RealFirstCohomology.IsRepresentedBy.eq {u v : RealFirstCohomology X}
    {a : SingularSimplex X 1 → ℝ} (hu : u.IsRepresentedBy a) (hv : v.IsRepresentedBy a) :
    u = v :=
  AddMonoidHom.ext fun h => by
    obtain ⟨z, rfl⟩ := cycleClass_surjective h
    exact (hu z).symm.trans (hv z)

/-- Every pair of classes of the two parts is the restriction of a class of the disjoint union. -/
theorem exists_map_inlMap_eq_map_inrMap_eq (u : RealFirstCohomology X)
    (v : RealFirstCohomology Y) :
    ∃ w : RealFirstCohomology (X ⊕ Y),
      RealFirstCohomology.map inlMap w = u ∧ RealFirstCohomology.map inrMap w = v := by
  obtain ⟨a, ha⟩ := exists_cochain_eq_cycleClass u
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass v
  let c : SingularSimplex (X ⊕ Y) 1 → ℝ := fun σ =>
    evalChain a (leftPart σ.toChain) + evalChain b (rightPart σ.toChain)
  have hc : evalChain c = (evalChain a).comp leftPart + (evalChain b).comp rightPart :=
    singularChains_addHom_ext fun σ => evalChain_toChain c σ
  have hac := isRealOneCocycle_of_cycleClass ha
  have hbc := isRealOneCocycle_of_cycleClass hb
  have hcoc : IsRealOneCocycle c := fun σ => by
    have h : evalChain c (singularBoundary (X ⊕ Y) 1 σ.toChain) = 0 := by
      rw [hc, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ← (singularBoundary_parts σ.toChain).1, ← (singularBoundary_parts σ.toChain).2]
      have key : ∀ {Z : Type} [TopologicalSpace Z] {d : SingularSimplex Z 1 → ℝ},
          IsRealOneCocycle d → (evalChain d).comp (singularBoundary Z 1) = 0 := fun hd =>
        singularChains_addHom_ext fun τ => by
          simp only [AddMonoidHom.comp_apply, τ.singularBoundary_eq_edge, map_add, map_sub,
            evalChain_toChain, AddMonoidHom.zero_apply]
          rw [hd τ]
          ring
      rw [show evalChain a (singularBoundary X 1 _) = 0 from DFunLike.congr_fun (key hac) _,
        show evalChain b (singularBoundary Y 1 _) = 0 from DFunLike.congr_fun (key hbc) _,
        add_zero]
    simp only [σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain] at h
    linarith
  obtain ⟨w, hw⟩ := exists_isRepresentedBy_of_isRealOneCocycle hcoc
  refine ⟨w, (hw.map inlMap).eq fun z => ?_, (hw.map inrMap).eq fun z => ?_⟩
  · rw [← ha z]
    refine DFunLike.congr_fun (singularChains_addHom_ext fun σ => ?_) z.1
    have e₁ : leftPart (SingularSimplex.toChain ((inlMap (Y := Y)).comp σ)) = σ.toChain :=
      chainPreimage_toChain _ _ σ
    have e₂ : rightPart (SingularSimplex.toChain ((inlMap (Y := Y)).comp σ)) = 0 := by
      rw [← pushChain_toChain]
      exact chainPreimage_of_disjoint _ _ (fun _ _ => Sum.inr_ne_inl) _
    simp only [evalChain_toChain, c, e₁, e₂, map_zero, add_zero]
  · rw [← hb z]
    refine DFunLike.congr_fun (singularChains_addHom_ext fun σ => ?_) z.1
    have e₁ : leftPart (SingularSimplex.toChain ((inrMap (X := X)).comp σ)) = 0 := by
      rw [← pushChain_toChain]
      exact chainPreimage_of_disjoint _ _ (fun _ _ => Sum.inl_ne_inr) _
    have e₂ : rightPart (SingularSimplex.toChain ((inrMap (X := X)).comp σ)) = σ.toChain :=
      chainPreimage_toChain _ _ σ
    simp only [evalChain_toChain, c, e₁, e₂, map_zero, zero_add]

/-- The first real cohomology of an empty space is trivial. -/
instance RealFirstCohomology.instSubsingleton [IsEmpty X] :
    Subsingleton (RealFirstCohomology X) :=
  ⟨fun u v => AddMonoidHom.ext fun h => by
    obtain ⟨z, rfl⟩ := cycleClass_surjective h
    have hz : z = 0 := Subtype.ext (DFunLike.congr_fun
      (singularChains_addHom_ext (f := AddMonoidHom.id (singularChains X 1)) (g := 0)
        fun σ => isEmptyElim (σ (stdSimplex.vertex 0))) z.1)
    rw [hz]
    simp⟩

namespace ClosedOrientedManifold

/-- The classes of a disjoint union restricting into two Lagrangians form a Lagrangian. -/
theorem isLagrangian_disjointUnion {S T : ClosedOrientedManifold 2}
    {L : Submodule ℝ (RealFirstCohomology S.carrier)}
    {L' : Submodule ℝ (RealFirstCohomology T.carrier)} (hL : IsLagrangian S.cupForm L)
    (hL' : IsLagrangian T.cupForm L') :
    IsLagrangian (S.disjointUnion T).cupForm
      (L.comap (RealFirstCohomology.map inlMap) ⊓ L'.comap (RealFirstCohomology.map inrMap)) := by
  unfold IsLagrangian at *
  refine Submodule.ext fun u => ⟨fun h => ⟨?_, ?_⟩, fun h v hv => ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, ← hL]
    intro a ha
    obtain ⟨v, hva, hvb⟩ := exists_map_inlMap_eq_map_inrMap_eq a (0 : RealFirstCohomology T.carrier)
    have := h v ⟨by simpa [hva] using ha, by simp [hvb]⟩
    rw [S.cupForm_disjointUnion T, hva, hvb] at this
    simpa using this
  · rw [SetLike.mem_coe, Submodule.mem_comap, ← hL']
    intro b hb
    obtain ⟨v, hva, hvb⟩ := exists_map_inlMap_eq_map_inrMap_eq (0 : RealFirstCohomology S.carrier) b
    have := h v ⟨by simp [hva], by simpa [hvb] using hb⟩
    rw [S.cupForm_disjointUnion T, hva, hvb] at this
    simpa using this
  · show (S.disjointUnion T).cupForm v u = 0
    rw [S.cupForm_disjointUnion T]
    have h1 := h.1
    have h2 := h.2
    rw [SetLike.mem_coe, Submodule.mem_comap] at h1 h2
    rw [← hL] at h1
    rw [← hL'] at h2
    rw [h1 _ hv.1, h2 _ hv.2, add_zero]

end ClosedOrientedManifold

end Canon

end
