import Canon.Models.NervePushout
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Colimit cocones of spans in the nerve of a category: the converse

`Canon.Models.NervePushout` shows that a pushout square of a category `C` gives a colimit cocone
(`SSet.IsColimitCocone`) of the span `Λ[2, 0] ⟶ nerve C`. Here we prove what is needed of the
converse: a colimit cocone of a span of `nerve C` has the universal property of a pushout for
morphisms of `C`, and every map `Λ[2, 0] ⟶ nerve C` is the span of two morphisms of `C`.

## Main results

* `SSet.app_edge_eq_of_isHomInitial`: a map to a nerve identifies parallel edges out of a vertex
  that is initial for mapping spaces.
* `NervePushout.hom_unique_of_isColimitCocone_coconeVertex`,
  `NervePushout.nonempty_hom_of_isColimitCocone_coconeVertex`: uniqueness and existence of the
  morphism out of a colimit cocone.
* `NervePushout.exists_eq_hornSpan`: maps `Λ[2, 0] ⟶ nerve C` are spans of morphisms.
* `NervePushout.isZero_coconeApex_of_isColimitCocone`: the apex of a colimit cocone of a span
  with zero feet is a zero object of `C`.
-/

universe u

noncomputable section

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

/-- Two edges out of a vertex `c` that is initial for mapping spaces, with the same target,
have the same composite with the degenerate edges at their ends: an edge of the mapping space
joining them is a square with degenerate sides. -/
theorem exists_compStruct_of_isHomInitial {Q : SSet.{u}} {c w : Q _⦋0⦌} (hc : IsHomInitial Q c)
    (E₀ E₁ : Edge c w) :
    ∃ Dg : Edge c w, Nonempty (Edge.CompStruct (Edge.id c) E₁ Dg) ∧
      Nonempty (Edge.CompStruct E₀ (Edge.id w) Dg) := by
  have hv : ∀ E : Edge c w, ∃ k : (Δ[0] : SSet.{u}) ⟶ homSpace Q c w,
      homSpaceCylinder k = fst _ _ ≫ yonedaEquiv.symm E.edge := fun E =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  obtain ⟨kf, hkf⟩ := hv E₀
  obtain ⟨kg, hkg⟩ := hv E₁
  obtain ⟨e⟩ :=
    nonempty_edge_of_trivialFibrations_toUnit (hc w) (yonedaEquiv kf) (yonedaEquiv kg)
  have hd0 : const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm e.edge = kf := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_zero e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hd1 : const (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm e.edge = kg := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_one e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hI : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hE : ∀ E : Edge c w, (yonedaEquiv.symm E.edge).app _
      (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = E.edge := fun E => by
    rw [hI]; exact yonedaEquiv_symm_app_id _
  have h₀ := homSpaceCylinder_app_of_const_comp _ kf _ hd0 _ hkf (stdSimplex.objMk₁ 1)
  have h₁ := homSpaceCylinder_app_of_const_comp _ kg _ hd1 _ hkg (stdSimplex.objMk₁ 1)
  rw [hE] at h₀ h₁
  exact exists_compStruct_of_homSpace_edge (yonedaEquiv.symm e.edge) E₀ E₁
    (h₀.symm.trans (congrArg
      (fun t =>
        (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, t))
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
    (h₁.symm.trans (congrArg
      (fun t =>
        (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, t))
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))

/-- A map to the nerve of a category sends two edges out of a vertex that is initial for mapping
spaces, with the same target, to the same edge: the nerve of a category composes strictly, and
degenerate edges are identities. -/
theorem app_edge_eq_of_isHomInitial {Q : SSet.{u}} {C : Type u} [SmallCategory C] {c w : Q _⦋0⦌}
    (hc : IsHomInitial Q c) (F : Q ⟶ nerve C) (E₀ E₁ : Edge c w) :
    F.app _ E₀.edge = F.app _ E₁.edge := by
  obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_of_isHomInitial hc E₀ E₁
  have eA := nerve.homEquiv_comp (cA.map F)
  have eB := nerve.homEquiv_comp (cB.map F)
  rw [Edge.map_id] at eA eB
  have eA' : nerve.homEquiv (E₁.map F) = nerve.homEquiv (Dg.map F) :=
    ((Category.id_comp _).symm.trans
      (congrArg (· ≫ nerve.homEquiv (E₁.map F)) (nerve.homEquiv_id _).symm)).trans eA
  have eB' : nerve.homEquiv (E₀.map F) = nerve.homEquiv (Dg.map F) :=
    ((Category.comp_id _).symm.trans
      (congrArg (nerve.homEquiv (E₀.map F) ≫ ·) (nerve.homEquiv_id _).symm)).trans eB
  exact congrArg Edge.edge (nerve.homEquiv.injective (eB'.trans eA'.symm))

/-- A vertex that is initial for mapping spaces has an edge to every vertex. -/
theorem nonempty_edge_of_isHomInitial {Q : SSet.{u}} {c : Q _⦋0⦌} (hc : IsHomInitial Q c)
    (w : Q _⦋0⦌) : Nonempty (Edge c w) := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc w)
  exact nonempty_edge_of_homSpace _ _ _ v

end SSet

namespace NervePushout

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory

variable {C : Type u} [SmallCategory C]

section Converse

variable {x'' x y'' : C} {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

/-- The apex edge of the edge of a morphism `m` of pushout cocones is the edge of `m`. -/
theorem apex_coconeEdge (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι) :
    (pullback.snd _ _ : coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _
      (coconeEdge s s' m hm).edge = ComposableArrows.mk₁ m := by
  show (pullback.snd _ _ : coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _
      (SSet.yonedaEquiv (edgeLift s s' m)) = _
  rw [← SSet.yonedaEquiv_comp, edgeLift, pullback.lift_snd, SSet.yonedaEquiv_comp, eMap_app_one]
  refine (edgeFunctor_apex s s' m _ _ ((1 : Fin 3), WalkingSpan.zero)
    ((2 : Fin 3), WalkingSpan.zero) (by rfl) (by rfl) (fun h => psi_one_ne 0 h) _
    (homOfLE (by decide), 𝟙 _)).trans ?_
  exact congrArg ComposableArrows.mk₁ (Category.comp_id m)

/-- The uniqueness half of the universal property: if the cocone of a pushout cocone `s` of `C`
is a colimit cocone of `nerve C`, then two morphisms of cocones from `s` to the same cocone are
equal. -/
theorem hom_unique_of_isColimitCocone_coconeVertex (s : PushoutCocone gpp fpp)
    (hs : IsColimitCocone (coconeVertex s)) (s' : PushoutCocone gpp fpp) (m m' : s.pt ⟶ s'.pt)
    (hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι)
    (hm' : s.ι ≫ (Functor.const WalkingSpan).map m' = s'.ι) : m = m' := by
  have h := app_edge_eq_of_isHomInitial hs
    (pullback.snd _ _ : coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _)
    (coconeEdge s s' m hm) (coconeEdge s s' m' hm')
  rw [apex_coconeEdge, apex_coconeEdge] at h
  exact mk₁_inj h

/-- The existence half of the universal property: if the cocone of a pushout cocone `s` of `C`
is a colimit cocone of `nerve C`, then there is a morphism from the apex of `s` to the apex of
every pushout cocone. -/
theorem nonempty_hom_of_isColimitCocone_coconeVertex (s : PushoutCocone gpp fpp)
    (hs : IsColimitCocone (coconeVertex s)) (s' : PushoutCocone gpp fpp) :
    Nonempty (s.pt ⟶ s'.pt) := by
  obtain ⟨E⟩ := nonempty_edge_of_isHomInitial hs (coconeVertex s')
  exact ⟨nerve.homEquiv (apexEdge E)⟩

end Converse

/-- A map from the horn `Λ[2, 0]` is the span of its two edges. -/
theorem eq_hornSpan_of_edges {X : SSet.{u}} (p : (Λ[2, 0] : SSet.{u}) ⟶ X) {a b c : X _⦋0⦌}
    (g : Edge a b) (f : Edge a c) (hg : p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₁) = g.edge)
    (hf : p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₂) = f.edge) : p = hornSpan g f := by
  apply horn₂₀.isPushout.hom_ext
  · rw [hornSpan, IsPushout.inl_desc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hg
  · rw [hornSpan, IsPushout.inr_desc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hf

/-- Every map from the horn `Λ[2, 0]` to the nerve of `C` is the span of two morphisms of `C`
with the same source. -/
theorem exists_eq_hornSpan (p : (Λ[2, 0] : SSet.{u}) ⟶ nerve C) :
    ∃ (x'' x y'' : C) (gpp : x'' ⟶ x) (fpp : x'' ⟶ y''),
      p = hornSpan.{u} (edgeOf gpp) (edgeOf fpp) := by
  have key : ∀ (a b c : (nerve C) _⦋0⦌) (g : Edge a b) (f : Edge a c),
      p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₁) = g.edge →
      p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₂) = f.edge →
      ∃ (x'' x y'' : C) (gpp : x'' ⟶ x) (fpp : x'' ⟶ y''),
        p = hornSpan.{u} (edgeOf gpp) (edgeOf fpp) := by
    intro a b c g f hg hf
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
    obtain ⟨gpp, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨fpp, rfl⟩ := nerve.edgeMk_surjective f
    exact ⟨a, b, c, gpp, fpp, eq_hornSpan_of_edges p _ _ hg hf⟩
  refine key _ _ _ (Edge.mk' (p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₁)))
    (Edge.mk (p.app _ (SSet.yonedaEquiv horn₂₀.ι₀₂)) ?_ rfl) rfl rfl
  exact (δ_app p 1 _).trans
    ((congrArg (p.app _) horn_δ_one_ι₀₁_ι₀₂.symm).trans (δ_app p 1 _).symm)

/-- In the nerve of a category, the apex of a colimit cocone of a span `x ⟵ x'' ⟶ y''` whose two
feet `x` and `y''` are zero objects is a zero object: every object `A` carries a cocone, all
morphisms from the apex to `A` are morphisms of cocones, so there is exactly one, and the apex is
isomorphic to `x`. -/
theorem isZero_coconeApex_of_isColimitCocone (p : (Λ[2, 0] : SSet.{u}) ⟶ nerve C)
    (c : (coconeSpace p) _⦋0⦌) (h₁ : IsZeroVertex (nerve C) (p.app _ hv₁))
    (h₂ : IsZeroVertex (nerve C) (p.app _ hv₂)) (hc : IsColimitCocone c) :
    IsZero (nerveEquiv (coconeApex c)) := by
  obtain ⟨x'', x, y'', gpp, fpp, rfl⟩ := exists_eq_hornSpan p
  rw [hornSpan_app_hv₁, SSet.isZeroVertex_nerve_iff_isZero] at h₁
  rw [hornSpan_app_hv₂, SSet.isZeroVertex_nerve_iff_isZero] at h₂
  obtain ⟨s, rfl⟩ : ∃ s : PushoutCocone gpp fpp, coconeVertex s = c :=
    ⟨_, coconeVertex_coconeOfVertex c⟩
  rw [coconeApex_coconeVertex, Equiv.apply_symm_apply]
  have key : ∀ A : C, Nonempty (s.pt ⟶ A) ∧ ∀ m m' : s.pt ⟶ A, m = m' := fun A => by
    have hw : gpp ≫ h₁.to_ A = fpp ≫ h₂.to_ A := by
      rw [← h₁.eq_of_src (h₁.to_ y'' ≫ h₂.to_ A) (h₁.to_ A), ← Category.assoc,
        h₂.eq_of_tgt (gpp ≫ h₁.to_ y'') fpp]
    have hs' : ∀ m : s.pt ⟶ A, s.ι ≫ (Functor.const WalkingSpan).map m =
        (PushoutCocone.mk (h₁.to_ A) (h₂.to_ A) hw).ι := fun m => by
      ext j
      rcases j with _ | _ | _
      · simp only [NatTrans.comp_app, Functor.const_map_app, PushoutCocone.condition_zero]
        exact (Category.assoc _ _ _).trans (congrArg (gpp ≫ ·) (h₁.eq_of_src _ _))
      · exact h₁.eq_of_src _ _
      · exact h₂.eq_of_src _ _
    exact ⟨nonempty_hom_of_isColimitCocone_coconeVertex s hc
        (PushoutCocone.mk (h₁.to_ A) (h₂.to_ A) hw), fun m m' =>
      hom_unique_of_isColimitCocone_coconeVertex s hc
        (PushoutCocone.mk (h₁.to_ A) (h₂.to_ A) hw) m m' (hs' m) (hs' m')⟩
  obtain ⟨t⟩ := (key x).1
  exact IsZero.of_iso h₁ ⟨t, s.inl, (key _).2 _ _, h₁.eq_of_src _ _⟩

end NervePushout
