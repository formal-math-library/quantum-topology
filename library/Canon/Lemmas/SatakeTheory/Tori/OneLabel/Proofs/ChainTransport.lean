import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepUnique

/-!
# Arrows of chains and of their transports

Let a map of operations be a node extension.  A chain over the whole is its transport to the part
with a modification of the bundle at the start.  So transport is injective on arrows, and it is
surjective on those between chains whose modifications agree.

## Main results

* `SatakeTheory.Tori.injective_curveTransport_map`: transport is injective on arrows.
* `SatakeTheory.Tori.exists_curveTransport_map_eq`: arrows between transports lift.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} {N : GlobalNode σ}
  {D : BunPoint X (hopfGroup k H) → Prop}
  (hD : ∀ {P Q : BunPoint X (hopfGroup k H)}, (P ⟶ Q) → D P → D Q)

section Arrows

variable (hA : IsNodeExtension o) (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)

omit [IsAlgClosed k] in
/-- The algebra of the image of a point under a morphism of prestacks. -/
theorem map_map_eq {W V : ClassicalPrestack k} (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    {a b : W.obj} (f : a ⟶ b) : V.p.map (T.map f) =
      eqToHom (T.w_obj a) ≫ W.p.map f ≫ eqToHom (T.w_obj b).symm :=
  Functor.congr_hom T.w f

omit [IsAlgClosed k] in
/-- The map of algebras of a point over the transport of a chain over the same algebra. -/
theorem stepParam_comp_eqToHom {c₁ c : (curveFibre X (hopfGroup k H) ρ).obj}
    (e : c₁.1.algebra = c.1.algebra)
    (m : (curveTransport X (hopfGroup k H) o).obj c₁ ⟶ (curveTransport X (hopfGroup k H) o).obj c)
    (e' : (curveFibre X (hopfGroup k H) σ).p.obj ((curveTransport X (hopfGroup k H) o).obj c₁) =
      (curveFibre X (hopfGroup k H) σ).p.obj ((curveTransport X (hopfGroup k H) o).obj c))
    (hm : (curveFibre X (hopfGroup k H) σ).p.map m = eqToHom e') :
    stepParam (v := (curveTransport X (hopfGroup k H) o).obj c₁) ⟨c₁, 𝟙 _⟩ ≫ eqToHom e =
      stepParam (v := (curveTransport X (hopfGroup k H) o).obj c₁) ⟨c, m⟩ := by
  let T := curveTransport X (hopfGroup k H) o
  let F' := curveFibre X (hopfGroup k H) σ
  have hinv : ∀ z : (sliceTotal T (T.obj c₁)).obj, inv (stepSource z).map =
      eqToHom (T.w_obj (stepChain z)) := fun z => by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [map_stepSource]
    exact eqToHom_trans _ _
  refine (congrArg (· ≫ eqToHom e) (congrArg (F'.p.map (𝟙 (T.obj c₁)) ≫ ·) (hinv ⟨c₁, 𝟙 _⟩))).trans
    (Eq.trans ?_ (congrArg (F'.p.map m ≫ ·) (hinv ⟨c, m⟩)).symm)
  rw [hm, F'.p.map_id, Category.id_comp]
  exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

include hA hN hN' in
/-- **Transport is injective on arrows** along a node extension. -/
theorem injective_curveTransport_map (c c' : (curveFibre X (hopfGroup k H) ρ).obj) :
    Function.Injective ((curveTransport X (hopfGroup k H) o).map :
      (c ⟶ c') → ((curveTransport X (hopfGroup k H) o).obj c ⟶
        (curveTransport X (hopfGroup k H) o).obj c')) := by
  let F := curveFibre X (hopfGroup k H) ρ
  let F' := curveFibre X (hopfGroup k H) σ
  let T := curveTransport X (hopfGroup k H) o
  intro ψ ψ' h
  have hm : F.p.map ψ' = F.p.map ψ := by
    have h' := congrArg F'.p.map h
    change F'.p.map (T.map ψ) = F'.p.map (T.map ψ') at h'
    rw [map_map_eq, map_map_eq] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h'.symm)
  obtain ⟨c₁, p, hp⟩ := F.exists_lift c (F.p.map ψ)
  have e : F.p.obj c₁ = F.p.obj c' := IsHomLift.codomain_eq F.p (F.p.map ψ) p
  have hmap : F.p.map p ≫ eqToHom e = F.p.map ψ := by
    rw [IsHomLift.fac' F.p (F.p.map ψ) p]
    simp
  obtain ⟨ψ₁, ⟨hψ₁, rfl⟩, -⟩ := F.existsUnique_factor p ψ (eqToHom e) hmap
  obtain ⟨ψ₂, ⟨hψ₂, rfl⟩, -⟩ := F.existsUnique_factor p ψ' (eqToHom e) (hmap.trans hm.symm)
  have hT : T.map ψ₂ = T.map ψ₁ := by
    obtain ⟨χ, -, hu⟩ := F'.existsUnique_factor (T.map p) (T.map (p ≫ ψ₁)) (F'.p.map (T.map ψ₁))
      ((F'.p.map_comp _ _).symm.trans (congrArg F'.p.map (T.map_comp p ψ₁).symm))
    refine (hu _ ⟨?_, (T.map_comp p ψ₂).symm.trans h.symm⟩).trans
      (hu _ ⟨rfl, (T.map_comp p ψ₁).symm⟩).symm
    rw [map_map_eq, map_map_eq, hψ₁, hψ₂]
  let y : (sliceTotal T (T.obj c₁)).obj := ⟨c₁, 𝟙 (T.obj c₁)⟩
  let y' : (sliceTotal T (T.obj c₁)).obj := ⟨c', T.map ψ₁⟩
  let χ₁ : y ⟶ y' := CategoryOfElements.homMk y y' ψ₁ (Category.id_comp (T.map ψ₁))
  let χ₂ : y ⟶ y' := CategoryOfElements.homMk y y' ψ₂ ((Category.id_comp _).trans hT)
  have hpush := isPush_stepModification hN hN' χ₁
  rw [show GlobalChain.Hom.map χ₁.1.1 = eqToHom e from hψ₁] at hpush
  have := (existsUnique_hom_of_isPush_stepModification hA hN hN' y y' e hpush).unique
    (y₁ := χ₁) (y₂ := χ₂) hψ₁ hψ₂
  exact congrArg (p ≫ ·) (congrArg Subtype.val this)

variable (huniq : ∀ (v : (curveFibre X (hopfGroup k H) σ).obj) (A : CommAlgCat.{u} k), IsReduced A →
    ∀ M M' : Modification A (stepPoints N v) (stepBundle v).torsor, M.map = M'.map →
      D ⟨A, M.source⟩ → D ⟨A, M'.source⟩ → Modification.IsPush (AlgHom.id k A) M M')

omit [IsAlgClosed k] in
include hD huniq in
/-- The modifications of two points over one chain are the same. -/
theorem isPush_stepModification_of_unique {v : (curveFibre X (hopfGroup k H) σ).obj}
    (y y' : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
    (e : (stepChain y).1.algebra = (stepChain y').1.algebra)
    (hparam : stepParam y ≫ eqToHom e = stepParam y') (hr : IsReduced (stepChain y').1.algebra)
    (hy : D (stepBundle (stepChain y))) (hy' : D (stepBundle (stepChain y'))) :
    Modification.IsPush (eqToHom e).hom (stepModification hN hN' y)
      (stepModification hN hN' y') := by
  have h := huniq v _ hr ((stepModification hN hN' y).push (eqToHom e).hom)
    (stepModification hN hN' y') (congrArg CommAlgCat.Hom.hom hparam) (hD
      (⟨eqToHom e, MapOver.ofPullback _ _⟩ : stepBundle (stepChain y) ⟶
        ⟨(stepChain y').1.algebra,
          ((stepModification hN hN' y).push (eqToHom e).hom).source⟩) hy) hy'
  simpa using (Modification.isPush_push (stepModification hN hN' y) (eqToHom e).hom).comp h

include hD hA hN hN' huniq in
/-- **Arrows between transports lift** between chains over one reduced algebra whose first bundles
have the property. -/
theorem exists_curveTransport_map_eq {c₁ c : (curveFibre X (hopfGroup k H) ρ).obj}
    (e : c₁.1.algebra = c.1.algebra) (hc₁ : D (stepBundle c₁)) (hc : D (stepBundle c))
    (hr : IsReduced c.1.algebra)
    (m : (curveTransport X (hopfGroup k H) o).obj c₁ ⟶ (curveTransport X (hopfGroup k H) o).obj c)
    (e' : (curveFibre X (hopfGroup k H) σ).p.obj ((curveTransport X (hopfGroup k H) o).obj c₁) =
      (curveFibre X (hopfGroup k H) σ).p.obj ((curveTransport X (hopfGroup k H) o).obj c))
    (hm : (curveFibre X (hopfGroup k H) σ).p.map m = eqToHom e') :
    ∃ g : c₁ ⟶ c, (curveTransport X (hopfGroup k H) o).map g = m := by
  obtain ⟨χ, -, -⟩ := existsUnique_hom_of_isPush_stepModification hA hN hN'
    (v := (curveTransport X (hopfGroup k H) o).obj c₁) ⟨c₁, 𝟙 _⟩ ⟨c, m⟩ e
    (isPush_stepModification_of_unique hD hN hN' huniq _ _ e (stepParam_comp_eqToHom e m e' hm) hr
      hc₁ hc)
  exact ⟨χ.1, (Category.id_comp _).symm.trans χ.2⟩

end Arrows

end SatakeTheory.Tori

end
