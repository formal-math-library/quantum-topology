import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ClopenSection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeSheaf

/-!
# Chains of one label whose first bundles have the same degrees

Let one Hecke colour with one label act on the module, for a torus.  Over a reduced algebra an
identification of the last bundles of two chains is one of the chains if their first bundles have
the same degrees.  So a chain whose last bundle is identified with that of a given chain, but which
meets no morphism out of it, has a first bundle of other degrees.

## Main results

* `SatakeTheory.Tori.exists_map_eq_of_degrees`
* `SatakeTheory.Tori.offPart_start_of_offSection`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.Hecke
open LanglandsStatement.ModuleOperation

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ σ : ModuleOperation.{u + 1}} {f : ρ ⟶ σ} {a : Fin ρ.src.points.index.card}
  (hρ : actingInputs ρ = {a}) (ha : (f.pre.act a).isSome) (hσ : actingInputs σ = ∅)
  (hl : Function.Bijective (labelMap f)) (hone : ∃! j, Reaches ρ a j)
  {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {d : Fin r → ℤ}

include hρ ha hσ hl hone in
/-- **Identifications of the last bundles lift** to chains whose first bundles have the same
degrees. -/
theorem exists_map_eq_of_degrees {c w : (curveFibre X (hopfGroup k H) ρ).obj}
    (hc : HasDegrees (coordinate e) d (stepBundle c))
    (hw : HasDegrees (coordinate e) d (stepBundle w))
    (hr : IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj w))
    (m : (curveTransport X (hopfGroup k H) f).obj c ⟶ (curveTransport X (hopfGroup k H) f).obj w) :
    ∃ g : c ⟶ w, (curveTransport X (hopfGroup k H) f).map g = m := by
  let F := curveFibre X (hopfGroup k H) ρ
  let F' := curveFibre X (hopfGroup k H) σ
  let T := curveTransport X (hopfGroup k H) f
  have hN := isLeastOverStart_colourNode hρ ha hσ hl
  let φ : F.p.obj c ⟶ F.p.obj w :=
    eqToHom (T.w_obj c).symm ≫ F'.p.map m ≫ eqToHom (T.w_obj w)
  obtain ⟨c₁, p, hp⟩ := F.exists_lift c φ
  have E : F.p.obj c₁ = F.p.obj w := IsHomLift.codomain_eq F.p φ p
  have hmap : F.p.map p ≫ eqToHom E = φ := by
    rw [IsHomLift.fac' F.p φ p]
    simp
  have E' : F'.p.obj (T.obj c₁) = F'.p.obj (T.obj w) :=
    (T.w_obj c₁).trans (E.trans (T.w_obj w).symm)
  obtain ⟨m₁, ⟨hm₁, hpm⟩, -⟩ := F'.existsUnique_factor (T.map p) m (eqToHom E') (by
    rw [map_map_eq, Category.assoc, Category.assoc, eqToHom_trans,
      ← eqToHom_trans E (T.w_obj w).symm, reassoc_of% hmap]
    simp [φ])
  obtain ⟨g, rfl⟩ := exists_curveTransport_map_eq (D := HasDegrees (coordinate e) d)
    (fun m h => HasDegrees.of_hom m h) (isNodeExtension_of_single hρ ha hσ hl) hN.inputs_eq_empty
    hN.start_le (fun v A hA M M' h h₁ h₂ => by
      obtain ⟨_⟩ := nonempty_unique_stepLabel hl hone v
      exact isPush_id_of_degrees (P := (stepBundle v).torsor) e h fun i => ⟨d i, h₁ i, h₂ i⟩) E
    (hc.of_hom ((cutFunctor (GlobalCut.start ρ)).map p)) hw hr m₁ E' hm₁
  exact ⟨p ≫ g, (T.map_comp _ _).trans hpm⟩


include hρ ha hσ hl hone in
/-- The start of a chain off the section of a chain of given degrees has other degrees. -/
theorem offPart_start_of_offSection {L : StackLine (bunStack X (hopfGroup k H))}
    {c w : (rootedTarget f L).obj} (hc : HasDegrees (coordinate e) d (stepBundle c.fst))
    {m : c.snd ⟶ w.snd} (hm : offSection (fiberProductSnd (curveTransport X (hopfGroup k H) f)
      ((forgetCurveRoots L σ).comp (BasedFunctor.id _))) c ⟨w, m⟩) :
    offPart (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees (coordinate e) d)
      (stepBundle w.fst) := by
  intro b m' hr hn hb
  let S : (rootedTarget f L).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    (fiberProductFst _ _).comp (cutFunctor (GlobalCut.start ρ))
  let W := rootedTarget f L
  let B := bunStack X (hopfGroup k H)
  obtain ⟨w', μ, hμ⟩ := W.exists_lift w (B.p.map m')
  have E : W.p.obj w' = B.p.obj b :=
    @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ (B.p.map m') μ hμ
  have hmap : W.p.map μ = B.p.map m' ≫ eqToHom E.symm := by
    rw [@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ (B.p.map m') μ hμ]
    exact Category.id_comp _
  obtain ⟨n, -, -⟩ := B.existsUnique_factor m' (S.map μ) (eqToHom E.symm) hmap.symm
  have hr' : IsReduced (W.p.obj w') := E ▸ hr
  obtain ⟨g, hg⟩ := exists_map_eq_of_degrees hρ ha hσ hl hone e hc (hb.of_hom n) hr'
    (c.iso.hom ≫ (forgetCurveRoots L σ).map (m ≫ μ.snd) ≫ w'.iso.inv)
  exact hm w' μ hr' (E ▸ hn) ⟨g, m ≫ μ.snd, (congrArg (· ≫ w'.iso.hom) hg).trans
    ((Category.assoc _ _ _).trans (congrArg (c.iso.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) w'.iso.inv_hom_id).trans (Category.comp_id _)))))⟩ rfl

end SatakeTheory.Tori

end
