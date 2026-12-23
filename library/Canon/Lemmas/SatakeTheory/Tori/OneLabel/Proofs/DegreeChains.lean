import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ClopenLifts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ChainTransport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.SingleColour

/-!
# Chains of one label and their last bundle

Let one Hecke colour with one label act on the module.  Over a reduced algebra a bundle of a torus
has at most one modification at a point with given degrees.  So an identification of the last
bundles of two chains is one of the chains on the clopen part where their first bundles have the
same degrees, and nowhere else.

## Main results

* `SatakeTheory.Tori.injective_curveTransport_map_of_single`
* `SatakeTheory.Tori.hasClopenLifts_curveTransport`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open LanglandsStatement.ModuleOperation

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ σ : ModuleOperation.{u + 1}} {f : ρ ⟶ σ} {a : Fin ρ.src.points.index.card}

/-- A colour with one label punctures one point. -/
theorem nonempty_unique_stepLabel (hl : Function.Bijective (labelMap f))
    (hone : ∃! j, Reaches ρ a j) (v : (curveFibre X (hopfGroup k H) σ).obj) :
    Nonempty (Unique (StepLabel (colourNode f a) v)) := by
  obtain ⟨j, hj, hu⟩ := hone
  obtain ⟨i, rfl⟩ := hl.2 j
  have hp : (nodeAt v (colourNode f a)).punctured =
      {labelMap (eqToHom (operation_eq v)) i} := by
    change _ '' _ = _
    rw [show (colourNode f a).punctured = {i} from Set.ext fun i' =>
      ⟨fun h => hl.1 (hu _ h), fun h => h ▸ hj⟩, Set.image_singleton]
  rw [StepLabel, hp]
  exact ⟨inferInstance⟩

variable (hρ : actingInputs ρ = {a}) (ha : (f.pre.act a).isSome) (hσ : actingInputs σ = ∅)
  (hl : Function.Bijective (labelMap f)) [IsAlgClosed k]

include hρ ha hσ hl

/-- Morphisms of chains are determined by their maps of the last bundles. -/
theorem injective_curveTransport_map_of_single (c c' : (curveFibre X (hopfGroup k H) ρ).obj) :
    Function.Injective ((curveTransport X (hopfGroup k H) f).map :
      (c ⟶ c') → ((curveTransport X (hopfGroup k H) f).obj c ⟶
        (curveTransport X (hopfGroup k H) f).obj c')) :=
  injective_curveTransport_map (isNodeExtension_of_single hρ ha hσ hl)
    (isLeastOverStart_colourNode hρ ha hσ hl).inputs_eq_empty
    (isLeastOverStart_colourNode hρ ha hσ hl).start_le c c'

variable (hone : ∃! j, Reaches ρ a j) {r : ℕ} {χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)}

include hone

/-- Identifications of the last bundles lift to chains on clopen parts when modifications with the
same degrees agree. -/
theorem hasClopenLifts_of_unique
    (huniq : ∀ {I : Type u} [Fintype I] [Unique I] {R A : CommAlgCat.{u} k}
      {x : I → (testScheme R ⟶ X)} {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)},
      IsReduced A → ∀ M M' : Modification A x P, M.map = M'.map → ∀ d,
        HasDegrees χ d ⟨A, M.source⟩ → HasDegrees χ d ⟨A, M'.source⟩ →
          Modification.IsPush (AlgHom.id k A) M M')
    (c : (curveFibre X (hopfGroup k H) ρ).obj) :
    HasClopenLifts (curveTransport X (hopfGroup k H) f) c := by
  let F := curveFibre X (hopfGroup k H) ρ
  let F' := curveFibre X (hopfGroup k H) σ
  let T := curveTransport X (hopfGroup k H) f
  have hN := isLeastOverStart_colourNode hρ ha hσ hl
  have key : ∀ {c₁ c : F.obj} (e : F.p.obj c₁ = F.p.obj c) (d : Fin r → ℤ),
      HasDegrees χ d (stepBundle c₁) → HasDegrees χ d (stepBundle c) → IsReduced (F.p.obj c) →
      ∀ (m : T.obj c₁ ⟶ T.obj c) (e' : F'.p.obj (T.obj c₁) = F'.p.obj (T.obj c)),
        F'.p.map m = eqToHom e' → ∃ g : c₁ ⟶ c, T.map g = m := fun e d h₁ h hr m e' hm =>
    exists_curveTransport_map_eq (fun m h => HasDegrees.of_hom m h)
      (isNodeExtension_of_single hρ ha hσ hl) hN.inputs_eq_empty hN.start_le
      (fun v A hA M M' h h₁ h₂ => by
        obtain ⟨_⟩ := nonempty_unique_stepLabel hl hone v
        exact huniq (P := (stepBundle v).torsor) hA M M' h d h₁ h₂) e h₁ h hr m e' hm
  intro w m hw
  let φ : F.p.obj c ⟶ F.p.obj w :=
    eqToHom (T.w_obj c).symm ≫ F'.p.map m ≫ eqToHom (T.w_obj w)
  obtain ⟨c₁, p, hp⟩ := F.exists_lift c φ
  have e : F.p.obj c₁ = F.p.obj w := IsHomLift.codomain_eq F.p φ p
  have hmap : F.p.map p ≫ eqToHom e = φ := by
    rw [IsHomLift.fac' F.p φ p]
    simp
  obtain ⟨n₁, e₁, he₁, hd₁⟩ := exists_degrees_cover χ (stepBundle c₁)
  obtain ⟨n₂, e₂, he₂, hd₂⟩ := exists_degrees_cover χ (stepBundle w)
  let t := CommAlgCat.algEquivOfIso (eqToIso e)
  have hc := (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2
    ((he₁.map t.toRingEquiv.toRingHom).mul_prod he₂)
  refine ⟨_, _, hc, fun l b ψ hb hl => ?_⟩
  obtain ⟨c₂, q, hq⟩ := F.exists_lift c₁ (eqToHom e ≫ F.p.map ψ)
  have E : F.p.obj c₂ = F.p.obj b := IsHomLift.codomain_eq F.p (eqToHom e ≫ F.p.map ψ) q
  have hmap' : F.p.map q = eqToHom e ≫ F.p.map ψ ≫ eqToHom E.symm := by
    rw [IsHomLift.fac' F.p (eqToHom e ≫ F.p.map ψ) q]
    simp
  have hpq : F.p.map (p ≫ q) ≫ eqToHom E = φ ≫ F.p.map ψ := by
    rw [F.p.map_comp, hmap', ← hmap]
    simp
  have h₁ := IsIdempotentElem.map_eq_one_of_map_mul_eq_one (F.p.map ψ).hom
    ((he₁.map t.toRingEquiv.toRingHom).idem _) hl
  obtain ⟨d₁, hd₁⟩ := hd₁ _ (stepBundle c₂) ((cutFunctor (GlobalCut.start ρ)).map q) (by
    change (F.p.map q).hom _ = 1
    rw [hmap']
    exact (congrArg (eqToHom E.symm : F.p.obj b ⟶ F.p.obj c₂).hom h₁).trans (map_one _))
  obtain ⟨d₂, hd₂⟩ := hd₂ _ (stepBundle b) ((cutFunctor (GlobalCut.start ρ)).map ψ)
    (IsIdempotentElem.map_eq_one_of_map_mul_eq_one (F.p.map ψ).hom (he₂.idem _)
      ((congrArg (F.p.map ψ).hom (mul_comm _ _)).trans hl))
  by_cases h : d₁ = d₂
  · subst h
    left
    have E' : F'.p.obj (T.obj c₂) = F'.p.obj (T.obj b) :=
      (T.w_obj c₂).trans (E.trans (T.w_obj b).symm)
    obtain ⟨m₂, ⟨hm₂, hpm⟩, -⟩ := F'.existsUnique_factor (T.map (p ≫ q)) (m ≫ T.map ψ)
      (eqToHom E') (by
        rw [F'.p.map_comp, map_map_eq, map_map_eq, Category.assoc, Category.assoc, eqToHom_trans,
          ← eqToHom_trans E (T.w_obj b).symm, reassoc_of% hpq]
        simp [φ]
        rfl)
    obtain ⟨g, rfl⟩ := key E d₁ hd₁ hd₂ hb m₂ E' hm₂
    exact ⟨(p ≫ q) ≫ g, (T.map_comp _ _).trans hpm⟩
  · right
    intro b' ψ' hb' hn g hg
    have hg' : F.p.map g = φ ≫ F.p.map ψ ≫ F.p.map ψ' := by
      have h' := congrArg F'.p.map hg
      rw [F'.p.map_comp, F'.p.map_comp, map_map_eq, map_map_eq, map_map_eq] at h'
      refine (cancel_mono (eqToHom (T.w_obj b').symm)).1 ((cancel_epi (eqToHom (T.w_obj c))).1
        (h'.trans ?_))
      simp [φ]
      rfl
    obtain ⟨g₂, -, -⟩ := F.existsUnique_factor (p ≫ q) g (eqToHom E ≫ F.p.map ψ') (by
      rw [reassoc_of% hpq, hg'])
    exact h (HasDegrees.eq hn (hd₁.of_hom ((cutFunctor (GlobalCut.start ρ)).map g₂))
      (hd₂.of_hom ((cutFunctor (GlobalCut.start ρ)).map ψ')))

/-- **Identifications of the last bundles lift to chains on clopen parts** for a torus: where the
first bundles have the same degrees. -/
theorem hasClopenLifts_curveTransport (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (c : (curveFibre X (hopfGroup k H) ρ).obj) :
    HasClopenLifts (curveTransport X (hopfGroup k H) f) c :=
  hasClopenLifts_of_unique hρ ha hσ hl hone (χ := coordinate e)
    (fun _ _ _ h d h₁ h₂ => isPush_id_of_degrees e h fun i => ⟨d i, h₁ i, h₂ i⟩) c

end SatakeTheory.Tori

end
