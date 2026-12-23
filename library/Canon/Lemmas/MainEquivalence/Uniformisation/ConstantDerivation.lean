import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.MainEquivalence.Covectors.TorsorDerivations
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantPoint

/-!
# The constant derivation of a bundle changed by a loop

Let a bundle over the dual numbers be changed from a constant one by a loop. Over affine parts of
the curve off the disc the functions on the new bundle have a derivation to those on the old one
that kills the constant functions.

## Main definitions and results

* `ClassicalLanglands.Glueing.IsConstantDerivation`: the constant derivations.
* `ClassicalLanglands.Glueing.exists_isConstantDerivation`: they exist off the disc.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TrivSqZeroExt
open HopfAlgebra (AffineTorsor dualNumberMap dualNumberMap_apply)
open SatakeTheory.CoarseFunctor
open scoped MonObj

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  (T : AffineTorsor k H B) {T' : AffineTorsor k H B'} {φ : B →ₐ[k] B'} {S S' : Type u} [CommRing S]
  [Algebra k S] [CommRing S'] [Algebra k S']

/-- The points of a torsor with values in an algebra. -/
def pointEquiv : (T →ₐ[k] S) ≃ ((Spec (.of S)).asOver (Spec (.of k)) ⟶ T.torsor.tot) :=
  algHomEquivSpec

variable {T}

/-- Points with values in another algebra. -/
theorem pointEquiv_comp (ψ : S →ₐ[k] S') (p : T →ₐ[k] S) :
    T.pointEquiv (ψ.comp p) = algHomEquivSpec ψ ≫ T.pointEquiv p :=
  algHomEquivSpec_comp ψ p

/-- The point of the base below a point of a torsor. -/
theorem pointEquiv_proj (p : T →ₐ[k] S) : T.pointEquiv p ≫ T.torsor.proj =
    algHomEquivSpec (p.comp (IsScalarTower.toAlgHom k B T)) :=
  (algHomEquivSpec_comp p (IsScalarTower.toAlgHom k B T)).symm

/-- The image of a point under a map of torsors. -/
@[reassoc]
theorem pointEquiv_specMap (f : Hom φ T T') (p : T' →ₐ[k] S) :
    T'.pointEquiv p ≫ f.specMap = T.pointEquiv (p.comp f.toAlgHom) :=
  (algHomEquivSpec_comp p f.toAlgHom).symm

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.Glueing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {P : OffPoint (LanglandsStatement.hopfGroup k H) C} {D : CommAlgCat.{u} k} {δ : P.algebra ⟶ D}
  {g : C.meet.obj (op D) ⟶ LanglandsStatement.hopfGroup k H}
  {E : Glueing P} {F : Glueing ((P.push δ).move g)}
  {B₁ B₂ : Type u} [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂] {φ : B₂ →ₐ[k] B₁}
  {N₁ : AffineTorsor k H B₁} {N₂ : AffineTorsor k H B₂} (e₁ : N₁.torsor.tot ⟶ E.torsor.tot)
  (f₂ : N₂.torsor.tot ⟶ F.torsor.tot) (q : AffineTorsor.Hom φ N₂ N₁)

/-- The derivation `τ` along a restriction is constant if the point of the new bundle over the dual
numbers that it gives is a constant point. -/
def IsConstantDerivation {S : Type u} [CommRing S] [Algebra k S] (a : N₁ →ₐ[k] S)
    (τ : N₂ →ₗ[k] S) : Prop :=
  ∃ t : N₂ →ₐ[k] DualNumber S, (∀ x, t x = inl (a (q.toAlgHom x)) + inr (τ x)) ∧
    E.IsConstantPoint F (N₁.pointEquiv ((inlAlgHom k S S).comp a) ≫ e₁) (N₂.pointEquiv t ≫ f₂)

variable {e₁ f₂ q} {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {a : N₁ →ₐ[k] S} {τ τ' : N₂ →ₗ[k] S}

/-- Constant derivations with values in another algebra. -/
theorem IsConstantDerivation.comp (h : IsConstantDerivation e₁ f₂ q a τ) (ψ : S →ₐ[k] S') :
    IsConstantDerivation e₁ f₂ q (ψ.comp a) (ψ.toLinearMap ∘ₗ τ) := by
  obtain ⟨t, ht, hc⟩ := h
  refine ⟨(dualNumberMap ψ).comp t, fun x ↦ ?_, ?_⟩
  · rw [AlgHom.comp_apply, ht, dualNumberMap_apply]
    simp
  · have h₁ : (inlAlgHom k S' S').comp (ψ.comp a) =
        (dualNumberMap ψ).comp ((inlAlgHom k S S).comp a) :=
      AlgHom.ext fun x ↦ by simp [dualNumberMap_apply]
    rw [h₁, AffineTorsor.pointEquiv_comp, AffineTorsor.pointEquiv_comp _ t, Category.assoc,
      Category.assoc]
    exact hc.precomp _

/-- **The constant derivation is determined** by its values on the base. -/
theorem IsConstantDerivation.eq [Mono (C.offMap.app (op D))] {j₂}
    (h₂ : BeilinsonDrinfeldGrassmannian.IsBaseChange N₂.torsor F.torsor j₂ f₂)
    (h : IsConstantDerivation e₁ f₂ q a τ) (h' : IsConstantDerivation e₁ f₂ q a τ')
    (hb : ∀ b, τ (algebraMap B₂ N₂ b) = τ' (algebraMap B₂ N₂ b)) : τ = τ' := by
  obtain ⟨t, ht, hc⟩ := h
  obtain ⟨t', ht', hc'⟩ := h'
  have hp : N₂.pointEquiv t ≫ N₂.torsor.proj = N₂.pointEquiv t' ≫ N₂.torsor.proj := by
    rw [AffineTorsor.pointEquiv_proj, AffineTorsor.pointEquiv_proj]
    exact congrArg _ (AlgHom.ext fun b ↦ by simp [ht, ht', hb])
  have htt : t = t' := N₂.pointEquiv.injective (hc.eq_of_isBaseChange h₂ hc' hp)
  refine LinearMap.ext fun x ↦ ?_
  simpa [ht, ht'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun htt x)

/-- **Constant derivations exist off the disc.** -/
theorem exists_isConstantDerivation [Mono (C.offMap.app (op D))] {n : P.push δ ⟶ P}
    (hn : P.toPush δ ≫ n = 𝟙 P) (w : C.meet.map n.map.op ≫ g = 1) {j₁ j₂}
    (h₁ : BeilinsonDrinfeldGrassmannian.IsBaseChange N₁.torsor E.torsor j₁ e₁)
    (h₂ : BeilinsonDrinfeldGrassmannian.IsBaseChange N₂.torsor F.torsor j₂ f₂)
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E (OffPoint.moveTo n w)).torsor.hom)
    {S₀ : Type u} [CommRing S₀] [Algebra k S₀] {N : AffineTorsor k H S₀} {χ : B₁ →ₐ[k] S₀}
    (a : AffineTorsor.Hom χ N₁ N) {v : B₂ →ₐ[k] DualNumber S₀}
    (hv : ∀ b, (v b).fst = χ (φ b))
    {c : (Spec (.of (DualNumber S₀))).asOver (Spec (.of k)) ⟶ C.off.obj (op D)}
    (hc₂ : c ≫ C.offMap.app (op D) = algHomEquivSpec v ≫ j₂)
    (hc₁ : c ≫ C.off.map δ.op ≫ C.offMap.app (op P.algebra) =
      algHomEquivSpec ((inlAlgHom k S₀ S₀).comp χ) ≫ j₁) :
    ∃ τ : N₂ →ₗ[k] N, IsTorsorDerivation (a.comp q (χ := χ.comp φ) fun _ ↦ rfl)
      ((sndHom S₀ S₀).restrictScalars k ∘ₗ v.toLinearMap) τ ∧
        IsConstantDerivation e₁ f₂ q a.toAlgHom τ := by
  have he : BeilinsonDrinfeldGrassmannian.IsBaseChange N.dualTarget.torsor E.torsor
      (c ≫ C.off.map δ.op ≫ C.offMap.app (op P.algebra))
      (N.dualHom.specMap ≫ a.specMap ≫ e₁) := by
    rw [hc₁, algHomEquivSpec_comp, Category.assoc]
    exact N.dualHom.isBaseChange.comp (a.isBaseChange.comp h₁)
  obtain ⟨f, hf, hef⟩ := exists_isConstantPoint E F he
  obtain ⟨p', hp', rfl⟩ := h₂.exists_lift hf _ hc₂.symm
  obtain ⟨p, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange hp'
  have hb : (fstHom k S₀ S₀).comp v = χ.comp φ := AlgHom.ext hv
  let r : N.torsor.tot ⟶ N₂.torsor.tot := N.dualRetract.specMap ≫ p.specMap
  let r' : N.torsor.tot ⟶ N₂.torsor.tot := a.specMap ≫ q.specMap
  have hproj : r ≫ N₂.torsor.proj = r' ≫ N₂.torsor.proj := by
    rw [Category.assoc, Category.assoc, p.isBaseChange.isPullback.w,
      N.dualRetract.isBaseChange.isPullback.w_assoc, q.isBaseChange.isPullback.w,
      a.isBaseChange.isPullback.w_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp, hb]
  have hs : N.dualRetract.specMap ≫ N.dualHom.specMap = 𝟙 _ :=
    (algHomEquivSpec_comp _ _).symm.trans
      ((congrArg _ (AlgHom.ext N.dualRetract_dualHom)).trans algHomEquivSpec_id)
  have hc : E.IsConstantPoint F (a.specMap ≫ e₁) (r ≫ f₂) := by
    have := hef.precomp N.dualRetract.specMap
    rwa [reassoc_of% hs, ← Category.assoc] at this
  have hc' : E.IsConstantPoint F (a.specMap ≫ e₁) (r' ≫ f₂) := by
    have := E.isConstantPoint_comp_hom (F := F) hn w (e := a.specMap ≫ e₁)
      (z := N.torsor.proj ≫ algHomEquivSpec (fstHom k S₀ S₀) ≫ c ≫ C.off.map δ.op) (by
        rw [Category.assoc, h₁.isPullback.w, a.isBaseChange.isPullback.w_assoc]
        simp only [Category.assoc]
        rw [hc₁, ← algHomEquivSpec_comp_assoc]
        exact congrArg (fun t => N.torsor.proj ≫ algHomEquivSpec t ≫ j₁) (AlgHom.ext fun _ ↦ rfl))
    rwa [Category.assoc, ← hq, ← Category.assoc] at this
  have hrr : r = r' := hc.eq_of_isBaseChange h₂ hc' hproj
  have hr (x : N₂) : N.dualRetract.toAlgHom (p.toAlgHom x) = a.toAlgHom (q.toAlgHom x) :=
    DFunLike.congr_fun (algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
      (hrr.trans (algHomEquivSpec_comp _ _).symm)) :
        N.dualRetract.toAlgHom.comp p.toAlgHom = a.toAlgHom.comp q.toAlgHom) x
  have hd := (isDualBase_dualNumber k S₀).isTorsorDerivation N.dualHom N.dualPart_mul
    N.coact_dualPart N.dual_decomp p (g := a.comp q (χ := χ.comp φ) fun _ ↦ rfl) hr
  have hπ := (isDualBase_dualNumber k S₀).isTorsorDerivation N.dualHom N.dualPart_mul
    N.coact_dualPart N.dual_decomp (AffineTorsor.Hom.id N.dualTarget) (g := N.dualRetract)
    fun _ ↦ rfl
  let θ : N.dualTarget →ₐ[k] DualNumber N :=
    dualHomOfDerivation N.dualRetract.toAlgHom N.dualPart hπ.leibniz
  have hθ : θ.comp N.dualHom.toAlgHom = inlAlgHom k N N := AlgHom.ext fun x ↦ by
    refine (congrArg₂ (fun y z ↦ (inl y + inr z : DualNumber N)) (N.dualRetract_dualHom x)
      (N.dualPart_dualHom x)).trans ?_
    simp
  refine ⟨_, hd, θ.comp p.toAlgHom, fun x ↦ ?_, ?_⟩
  · exact congrArg (fun y ↦ (inl y + inr (N.dualPart (p.toAlgHom x)) : DualNumber N)) (hr x)
  · have h := hef.precomp (N.dualTarget.pointEquiv θ)
    rwa [AffineTorsor.pointEquiv_specMap_assoc, hθ, AffineTorsor.pointEquiv_specMap_assoc,
      AffineTorsor.pointEquiv_specMap_assoc] at h

end ClassicalLanglands.Glueing

end
