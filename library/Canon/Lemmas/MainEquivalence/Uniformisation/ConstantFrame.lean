import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Uniformisation.DualSeries
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm

/-!
# The constant frame of a bundle changed by a loop

Let a bundle with a section on the disc at a point of a curve be changed by the loop `1 + ε u`. In a
chart around the point, the new bundle has over the punctured disc the section of the old one, and
it has its section on the disc. They differ by `u`.

## Main results

* `ClassicalLanglands.exists_chartFrame`
* `ClassicalLanglands.Glueing.exists_constantFrame`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian HopfAlgebra LaurentSeries TensorProduct
open IsUniformizerAt (expansionWith)
open scoped MonObj PowerSeries LaurentSeries

/-- The action of the group on the points of a torsor. -/
theorem HopfAlgebra.AffineTorsor.pointEquiv_act {k H B S : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing S]
    [Algebra k S] (T : AffineTorsor k H B) (p : T →ₐ[k] S) (g : Points k H S) :
    T.pointEquiv (T.act p g) =
      lift (T.pointEquiv p) (algHomEquivSpec g.val.ofConv) ≫ T.torsor.act :=
  (SchemeTorsor.lift_specAct T.isAlgebraCoaction p _).symm

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {A : Type u} [CommRing A]
  [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {ε : A →ₐ[k] k⟦X⟧}

/-- **Sections on the disc in a chart** that contains the disc. -/
theorem exists_chartFrame (hε : discMap ht = algHomEquivSpec ε ≫ j) {R : Type u} [CommRing R]
    [Algebra k R] {N : AffineTorsor k H (R ⊗[k] A)}
    {T : SchemeTorsor (LanglandsStatement.hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {e} (h : IsBaseChange N.torsor T (prodChart j R) e) {s : discOver k R ⟶ T.tot}
    (hs : s ≫ T.proj = discMapOver ht R) :
    ∃ σ : N →ₐ[k] R⟦X⟧, N.pointEquiv σ ≫ e = s ∧
      ∀ b, σ (algebraMap _ N b) = expansionWith ε R b := by
  have hd : algHomEquivSpec (expansionWith ε R) ≫ prodChart j R = discMapOver ht R :=
    IsUniformizerAt.algHomEquivSpec_expansionWith_comp ht hε R
  obtain ⟨σ, hσ⟩ := N.pointEquiv.surjective (h.isPullback.lift s _ (hs.trans hd.symm))
  refine ⟨σ, (congrArg (· ≫ e) hσ).trans (h.isPullback.lift_fst _ _ _), fun b ↦ ?_⟩
  refine DFunLike.congr_fun (algHomEquivSpec.injective ((N.pointEquiv_proj σ).symm.trans
    ((congrArg (· ≫ N.torsor.proj) hσ).trans (h.isPullback.lift_snd _ _ _)))) b

namespace Glueing

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {ht}
  {P : OffPoint (LanglandsStatement.hopfGroup k H) (pointCover ht)} {E : Glueing P}
  {N₁ : AffineTorsor k H (P.algebra ⊗[k] A)} {N₂ : AffineTorsor k H (DualNumber P.algebra ⊗[k] A)}
  {e₁ : N₁.torsor.tot ⟶ E.torsor.tot}

/-- Frames on the disc give constant points over the punctured disc. -/
theorem isConstantPoint_act {D : CommAlgCat.{u} k} {δ : P.algebra ⟶ D} {g : LoopGroup k H D}
    {F : Glueing ((P.push δ).move (loopSection k H D g))} {B : Type u} [CommRing B] [Algebra k B]
    {N : AffineTorsor k H B} {j' : (Spec (.of B)).asOver (Spec (.of k)) ⟶
      X ⊗ (algSpec (.of k)).obj (op D)} {f₂ : N.torsor.tot ⟶ F.torsor.tot}
    (h₂ : IsBaseChange N.torsor F.torsor j' f₂) {σ : N₁ →ₐ[k] P.algebra⟦X⟧}
    (hσ : N₁.pointEquiv σ ≫ e₁ = E.frame) {τ : N →ₐ[k] D⟦X⟧} (hτ : N.pointEquiv τ ≫ f₂ = F.frame)
    {S : Type u} [CommRing S] [Algebra k S] (Θ : D⸨X⸩ →ₐ[k] S) :
    E.IsConstantPoint F (N₁.pointEquiv ((Θ.comp (mapCoeffAlgHom δ.hom)).comp
        ((ofPowerSeriesAlgHom k P.algebra).comp σ)) ≫ e₁)
      (N.pointEquiv (N.act (Θ.comp ((ofPowerSeriesAlgHom k D).comp τ)) (pointsMap k H Θ g)⁻¹) ≫
        f₂) := by
  have hc := (isConstantPoint_frame (E := E) (F := F)).precomp (algHomEquivSpec Θ)
  have h₁ : algHomEquivSpec Θ ≫ algHomEquivSpec (mapCoeffAlgHom δ.hom) ≫
      algHomEquivSpec (ofPowerSeriesAlgHom k P.algebra) ≫ E.frame =
        N₁.pointEquiv ((Θ.comp (mapCoeffAlgHom δ.hom)).comp
          ((ofPowerSeriesAlgHom k P.algebra).comp σ)) ≫ e₁ := by
    rw [AffineTorsor.pointEquiv_comp, AffineTorsor.pointEquiv_comp, algHomEquivSpec_comp, ← hσ]
    simp only [Category.assoc]
  have h₃ : algHomEquivSpec Θ ≫ lift (algHomEquivSpec (ofPowerSeriesAlgHom k D) ≫ F.frame)
      (loopSection k H D g⁻¹) ≫ F.torsor.act = N.pointEquiv (N.act (Θ.comp
        ((ofPowerSeriesAlgHom k D).comp τ)) (pointsMap k H Θ g)⁻¹) ≫ f₂ := by
    rw [AffineTorsor.pointEquiv_act, Category.assoc, h₂.act, comp_lift_assoc, lift_fst_assoc,
      lift_snd, AffineTorsor.pointEquiv_comp, AffineTorsor.pointEquiv_comp]
    refine (comp_lift_assoc (algHomEquivSpec Θ) _ _ _).trans
      (congrArg₂ (fun a b ↦ CartesianMonoidalCategory.lift a b ≫ F.torsor.act) ?_ ?_)
    · rw [← hτ]
      simp only [Category.assoc]
    · rw [← map_inv]
      exact (algHomEquivSpec_comp Θ _).symm
  rw [loopSection_inv] at h₃
  exact (congrArg₂ (E.IsConstantPoint F) h₁ h₃).mp hc

/-- The frame of the bundle changed by a loop is at `ε = 0` the old one. -/
theorem map_chartFrame {Q : OffPoint (LanglandsStatement.hopfGroup k H) (pointCover ht)}
    {F : Glueing Q} {m : Q ⟶ P} {B : Type u} [CommRing B] [Algebra k B] {N : AffineTorsor k H B}
    {j' : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X ⊗ (algSpec (.of k)).obj (op Q.algebra)}
    {f₂ : N.torsor.tot ⟶ F.torsor.tot} (h₂ : IsBaseChange N.torsor F.torsor j' f₂)
    {φ : B →ₐ[k] P.algebra ⊗[k] A} {q : AffineTorsor.Hom φ N N₁}
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E m).torsor.hom) {σ : N₁ →ₐ[k] P.algebra⟦X⟧}
    (hσ : N₁.pointEquiv σ ≫ e₁ = E.frame) {τ : N →ₐ[k] Q.algebra⟦X⟧}
    (hτ : N.pointEquiv τ ≫ f₂ = F.frame)
    (hb : ∀ b, PowerSeries.mapAlgHom m.map.hom (τ (algebraMap B N b)) =
      σ (algebraMap (P.algebra ⊗[k] A) N₁ (φ b))) :
    (PowerSeries.mapAlgHom m.map.hom).comp τ = σ.comp q.toAlgHom := by
  refine N.pointEquiv.injective (h₂.isPullback.hom_ext ?_ ?_)
  · rw [AffineTorsor.pointEquiv_comp, Category.assoc, hτ, ← AffineTorsor.pointEquiv_specMap,
      Category.assoc, hq, reassoc_of% hσ]
    exact (F.frame_hom E m).symm
  · rw [AffineTorsor.pointEquiv_proj, AffineTorsor.pointEquiv_proj]
    exact congrArg _ (AlgHom.ext fun b ↦ (hb b).trans (congrArg σ (q.map_algebraMap b).symm))

/-- **The constant frame** of the bundle changed by the loop `1 + ε u` is a frame on the disc, moved
by `-u`. -/
theorem exists_constantFrame {u : tangentSpace k H P.algebra⸨X⸩}
    {F : Glueing ((P.push (toDualNumbers P.algebra)).move
      (loopSection k H (dualNumbers P.algebra) (tangentLoop u)))}
    {f₂ : N₂.torsor.tot ⟶ F.torsor.tot}
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k P.algebra P.algebra)
      (AlgHom.id k A)) N₂ N₁}
    (w : (pointCover ht).meet.map (ofDualNumbers P.algebra).op ≫
      loopSection k H (dualNumbers P.algebra) (tangentLoop u) = 1)
    (hε : discMap ht = algHomEquivSpec ε ≫ j)
    (h₂ : IsBaseChange N₂.torsor F.torsor (prodChart j (DualNumber P.algebra)) f₂)
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E (OffPoint.moveTo P.ofConstant w)).torsor.hom)
    {σ : N₁ →ₐ[k] P.algebra⟦X⟧} (hσ : N₁.pointEquiv σ ≫ e₁ = E.frame)
    (hσ' : σ.comp (IsScalarTower.toAlgHom k (P.algebra ⊗[k] A) N₁) = expansionWith ε P.algebra)
    {S : Type u} [CommRing S] [Algebra k S] (f : P.algebra⸨X⸩ →ₐ[k] S) :
    ∃ (β : N₂ →ₐ[k] DualNumber (P.algebra⟦X⟧)) (c : N₂ →ₐ[k] DualNumber S),
      (HopfAlgebra.dualNumberMap (f.comp (ofPowerSeriesAlgHom k P.algebra))).comp β =
        N₂.act c (tangentPoint (tangentBaseChange f u)) ∧
      β.comp (IsScalarTower.toAlgHom k (DualNumber P.algebra ⊗[k] A) N₂) =
        dualChartHom (expansionWith ε P.algebra) ∧
      (∀ a, (β a).fst = σ (q.toAlgHom a)) ∧
      E.IsConstantPoint F (N₁.pointEquiv ((HopfAlgebra.inlAlgHom k S).comp
        ((f.comp (ofPowerSeriesAlgHom k P.algebra)).comp σ)) ≫ e₁) (N₂.pointEquiv c ≫ f₂) := by
  obtain ⟨Θ, hΘ⟩ := exists_dualHom (k := k) C_eps_mul_C_eps
    (bijective_dualLaurent (A := P.algebra)) f
  obtain ⟨Θ', hΘ'⟩ := exists_dualHom (k := k) C_eps_mul_C_eps'
    (bijective_dualPower (A := P.algebra)) (AlgHom.id k _)
  obtain ⟨τ, hτ, hτ'⟩ := exists_chartFrame ht hε h₂ F.frame_proj
  have hτb : τ.comp (IsScalarTower.toAlgHom k (DualNumber P.algebra ⊗[k] A) N₂) =
    expansionWith ε (DualNumber P.algebra) := AlgHom.ext hτ'
  let v := tangentPoint (tangentBaseChange f u)
  refine ⟨Θ'.comp τ, N₂.act (Θ.comp ((ofPowerSeriesAlgHom k _).comp τ)) v⁻¹, ?_, ?_, fun a ↦ ?_, ?_⟩
  · rw [← N₂.act_mul, inv_mul_cancel, N₂.act_one, ← AlgHom.comp_assoc,
      ← comp_ofPowerSeriesAlgHom hΘ hΘ', AlgHom.comp_assoc]
  · rw [AlgHom.comp_assoc, hτb, comp_expansionWith hΘ']
  · refine (fst_dualPower hΘ' (τ a)).trans (DFunLike.congr_fun
      (map_chartFrame h₂ hq hσ hτ fun b ↦ ?_) a)
    rw [hτ']
    exact (mapAlgHom_expansionWith ε _ b).trans (DFunLike.congr_fun hσ' _).symm
  · have hc := isConstantPoint_act h₂ hσ hτ Θ
    rw [comp_mapCoeffAlgHom hΘ, pointsMap_tangentLoop hΘ] at hc
    exact hc

end Glueing

end ClassicalLanglands
