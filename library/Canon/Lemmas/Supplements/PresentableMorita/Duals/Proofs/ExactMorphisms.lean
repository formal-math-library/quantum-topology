import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Criterion
import Canon.Lemmas.FoundationalLemmas.WeakPullback.Isofibration
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CompanionAdjunction
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Coresolution
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InvariantAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LevelRealisations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Transport
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Whiskerings

/-!
# Exact morphisms of arrows

A morphism `ψ : L ⟶ N` of arrows is exact if `N`, restricted along the first end of `ψ`, is the
extension of `L` along the last one. Then `N` has a right adjoint if `L` has one. Exactness is seen
on underlying objects.

## Main definitions and results

* `Supplements.IsSegalFamily.isInvertibleEdge_of_sides`
* `Supplements.IsSegalFamily.isInvertibleEdge_of_degenerate_side`
* `Supplements.IsExactMorphism ev ψ`
* `Supplements.IsExactMorphism.hasRightAdjointArrow`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open LocalizationExistence (isInvertibleEdge_app)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The first end of arrows is an isofibration. -/
theorem IsSegalFamily.isIsofibration_source (hΦ : IsSegalFamily Φ) :
    IsIsofibration (Φ.δ 1 : Φ _⦋1⦌ ⟶ Φ _⦋0⦌) := by
  have := hΦ.quasicategory_zero
  have h := hΦ.isIsofibration_ends.trans
    (ComplementaryLemmas.WeakPullback.isIsofibration_fst (Φ _⦋0⦌) (Φ _⦋0⦌))
  rwa [lift_fst] at h

/-- A morphism of triangles is invertible if its two sides are. -/
theorem IsSegalFamily.isInvertibleEdge_of_sides (hΦ : IsSegalFamily Φ) (E : Φ _⦋2⦌ _⦋1⦌)
    (h₂ : (Φ _⦋1⦌).IsInvertibleEdge ((Φ.δ 2).app _ E))
    (h₀ : (Φ _⦋1⦌).IsInvertibleEdge ((Φ.δ 0).app _ E)) : (Φ _⦋2⦌).IsInvertibleEdge E := by
  have := hΦ.quasicategory_zero
  have := hΦ.isIsofibration_ends.1
  have hs : IsIsofibration (Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
    have h := hΦ.isIsofibration_source
    rwa [show Φ.δ (1 : Fin 2) = Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op from
      congrArg (fun t => Φ.map (Quiver.Hom.op t)) SimplexCategory.δ_one_eq_const] at h
  have sq := IsPullback.of_hasPullback (Φ.δ (0 : Fin 2))
    (Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  have hπ := hΦ.rlp_lift 0
  have := (hs.of_isPullback sq.flip).1
  have := quasicategory_of_rlp hπ
  refine (isInvertibleEdge_iff_edge (SSet.Edge.mk' E)).1 ((isEquivalence_of_trivialFibration _
    fun _ => hπ _ inferInstance).isInvertibleEdge_of_map _
      (IsInvertibleEdge.of_isPullback hs.2.2.1 sq _ ?_ ?_))
  · refine (isInvertibleEdge_iff_edge _).2 ((congrArg (Φ _⦋1⦌).IsInvertibleEdge ?_).mp h₂)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((pullback.lift_fst _ _
      (firstEdge_lastFace Φ 0)).trans (firstEdge_zero (Φ := Φ))) _) E).symm
  · refine (isInvertibleEdge_iff_edge _).2 ((congrArg (Φ _⦋1⦌).IsInvertibleEdge ?_).mp h₀)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
      (firstEdge_lastFace Φ 0)) _) E).symm

/-- Let `E` be two morphisms of arrows side by side, to two identities. If the first one is an
identity arrow on a morphism of level `0`, up to equivalence, then their composite is invertible on
underlying objects if the second one is. -/
theorem IsSegalFamily.isInvertibleEdge_of_degenerate_side (hΦ : IsSegalFamily Φ) {U : SSet.{u}}
    [SSet.Quasicategory U] (ev : Φ _⦋1⦌ ⟶ U) (E : Φ _⦋2⦌ _⦋1⦌) {φ : Φ _⦋0⦌ _⦋1⦌} (τ : Φ _⦋1⦌ _⦋2⦌)
    (h₁ : (Φ _⦋1⦌).δ 1 τ = (Φ.δ 2).app _ E) (h₀ : (Φ _⦋1⦌).δ 0 τ = (Φ.σ 0).app _ φ)
    (h₂ : (Φ _⦋1⦌).IsInvertibleEdge ((Φ _⦋1⦌).δ 2 τ))
    (hE : (Φ _⦋2⦌).δ 0 E = (Φ.σ 0).app _ ((Φ _⦋1⦌).δ 0 ((Φ.δ 0).app _ E)))
    (h : U.IsInvertibleEdge (ev.app _ ((Φ.δ 0).app _ E))) :
    U.IsInvertibleEdge (ev.app _ ((Φ.δ 1).app _ E)) := by
  obtain ⟨_, _, hi, hl⟩ := hΦ.isIsofibration_ends
  have := hΦ.quasicategory_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (Φ.δ 0).app _ E := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (Φ.δ 0).app _ τ := ⟨_, rfl⟩
  rw [← hc] at hE h
  have hθ₁ : (Φ _⦋0⦌).δ 1 θ = (Φ.δ 1).app _ c := by
    rw [hθ, ← SSet.δ_naturality_apply, h₁, hc]
    exact app_map_map_eq (by decide) E
  have hθ₀ : (Φ _⦋0⦌).δ 0 θ = φ := by
    rw [hθ, ← SSet.δ_naturality_apply, h₀]
    exact app_map_map_eq_self (by decide) φ
  have hθ₂ : (Φ _⦋0⦌).IsInvertibleEdge ((Φ _⦋0⦌).δ 2 θ) := by
    rw [hθ, ← SSet.δ_naturality_apply]
    exact isInvertibleEdge_app _ h₂
  -- the source of the second morphism, moved along an equivalence of its first end
  obtain ⟨k, hk, hkp, hki⟩ : ∃ k : Φ _⦋1⦌ _⦋1⦌, (Φ _⦋1⦌).δ 1 k = (Φ _⦋1⦌).δ 1 c ∧
      (segalFamilyEnds Φ).app _ k = ((Φ _⦋0⦌).δ 2 θ, (Φ _⦋0⦌).σ 0
      ((Φ _⦋0⦌).δ 1 ((Φ.δ 0).app _ c))) ∧
        (Φ _⦋1⦌).IsInvertibleEdge k := by
    let f : SSet.Edge ((segalFamilyEnds Φ).app _ ((Φ _⦋1⦌).δ 1 c))
        ((Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).δ 0 ((Φ _⦋0⦌).δ 2 θ,
          (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 ((Φ.δ 0).app _ c)))) :=
      SSet.Edge.mk ((Φ _⦋0⦌).δ 2 θ, (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 ((Φ.δ 0).app _ c))) (Prod.ext
        ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) θ).symm.trans ((congrArg _ hθ₁).trans
          (SSet.δ_naturality_apply _ _ _).symm))
        ((SSet.δ_comp_σ_succ_apply (0 : Fin 1) _).trans (SSet.δ_naturality_apply _ _ _).symm)) rfl
    have hf : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}).IsInvertibleEdge f.edge :=
      isInvertibleEdge_mk hθ₂ (isInvertibleEdge_σ _)
    obtain ⟨I⟩ := hf
    obtain ⟨x, e, ⟨I'⟩, he⟩ := hl _ _ f ⟨I.ofEq rfl⟩
    exact ⟨e.edge, e.src_eq, he, ⟨I'.ofEq rfl⟩⟩
  have hkc := isCoCartesianEdge_of_isInvertibleEdge hi (SSet.Edge.mk' k) hki
  obtain ⟨τ', hτ₂, hτ₁, hτ⟩ := IsCoCartesianEdge.exists_two_simplex hkc c hk.symm
    ((θ, (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ c)) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋2⦌)
    ((congrArg (fun z => (((Φ _⦋0⦌).δ 2 θ, z) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋1⦌))
      (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _)).trans hkp.symm)
    (Prod.ext hθ₁ (SSet.δ_comp_σ_succ_apply 0 _))
  have hτs : (Φ.δ 1).app _ τ' = θ := congrArg Prod.fst hτ
  have hτe : (Φ.δ 0).app _ τ' = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ c) := congrArg Prod.snd hτ
  obtain ⟨c', hc'⟩ : ∃ c', c' = (Φ _⦋1⦌).δ 0 τ' := ⟨_, rfl⟩
  have hc's : (Φ.δ 1).app _ c' = φ := by
    rw [hc', SSet.δ_naturality_apply, hτs, hθ₀]
  have hc'₀ : (Φ _⦋1⦌).δ 0 c' = (Φ _⦋1⦌).δ 0 c := by
    rw [hc', ← hτ₁]
    exact SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) τ'
  have hevc' : U.IsInvertibleEdge (ev.app _ c') := by
    have h₃ := (isInvertibleEdge_δ_zero_iff (ev.app _ τ') (by
      rw [← SSet.δ_naturality_apply, hτ₂]
      exact isInvertibleEdge_app ev hki)).2 (by rwa [← SSet.δ_naturality_apply, hτ₁])
    rwa [← SSet.δ_naturality_apply, ← hc'] at h₃
  -- the triangle of triangles
  obtain ⟨m, hm₀, hm₁, hma, hmb⟩ := hΦ.exists_triangle_of_target ((Φ.σ 0).app _ c') E τ τ'
    (hθ.symm.trans hτs.symm) (by rw [hE, ← SSet.δ_naturality_apply, hc'₀])
    ((app_map_map_eq (by decide) _).trans ((congrArg _ hc's).trans h₀.symm))
    ((app_map_map_eq_self (by decide) _).trans hc') h₁.symm (hc.symm.trans hτ₁.symm)
  have hd := isInvertibleEdge_app (Φ.δ 1) (hΦ.isInvertibleEdge_of_sides ((Φ _⦋2⦌).δ 2 m)
    (by rwa [SSet.δ_naturality_apply, hma]) (by rwa [SSet.δ_naturality_apply, hmb, hτ₂]))
  have h₃ := (isInvertibleEdge_δ_zero_iff (ev.app _ ((Φ.δ 1).app _ m)) (by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    exact isInvertibleEdge_app ev hd)).1 (by
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hm₀]
      exact (congrArg (fun x => U.IsInvertibleEdge (ev.app _ x))
        (app_map_map_eq_self (by decide) c')).mpr hevc')
  rwa [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hm₁] at h₃

/-- Left adjoints compose. -/
theorem hasRightAdjointArrow_of_triangle (hΦ : IsSegalFamily Φ) (P : Φ _⦋2⦌ _⦋0⦌)
    (h₂ : HasRightAdjointArrow ((Φ.δ 2).app _ P)) (h₀ : HasRightAdjointArrow ((Φ.δ 0).app _ P)) :
    HasRightAdjointArrow ((Φ.δ 1).app _ P) := by
  let t : (FamilyBicat.triangles ((vertexOf Φ 2 0).app _ P) ((vertexOf Φ 2 1).app _ P)
      ((vertexOf Φ 2 2).app _ P) : SSet.{u}) _⦋0⦌ :=
    ⟨P, mem_simplicesWith_iff.2 fun j => by fin_cases j <;> rfl⟩
  have e₂ : ((FamilyBicat.firstSide _ _ _).app _ t).1 = (Φ.δ 2).app _ P :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => (Φ.map θ.op).app _ P)
      (by ext i : 3; fin_cases i <;> rfl)
  have e₀ : ((FamilyBicat.secondSide _ _ _).app _ t).1 = (Φ.δ 0).app _ P :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => (Φ.map θ.op).app _ P)
      (by ext i : 3; fin_cases i <;> rfl)
  have e₁ : ((FamilyBicat.longSide _ _ _).app _ t).1 = (Φ.δ 1).app _ P :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => (Φ.map θ.op).app _ P)
      (by ext i : 3; fin_cases i <;> rfl)
  obtain ⟨_, ⟨a₂⟩⟩ := (hasRightAdjointArrow_iff hΦ _).1 (e₂ ▸ h₂)
  obtain ⟨_, ⟨a₀⟩⟩ := (hasRightAdjointArrow_iff hΦ _).1 (e₀ ▸ h₀)
  obtain ⟨⟨r⟩⟩ := CobordismLow.isLeftAdjoint_of_iso (FamilyBicat.triangleIso hΦ t)
    (CobordismLow.isLeftAdjoint_comp (.mk a₂) (.mk a₀))
  exact e₁ ▸ (hasRightAdjointArrow_iff hΦ _).2 ⟨_, ⟨r.adj⟩⟩

/-- Underlying objects detect invertible morphisms of arrows over identities. -/
theorem isInvertibleEdge_of_underlying {U : SSet.{u}} [SSet.Quasicategory U] {ev : Φ _⦋1⦌ ⟶ U}
    (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev)) {x y : Φ _⦋1⦌ _⦋0⦌}
    (e : SSet.Edge x y) {a b : Φ _⦋0⦌ _⦋0⦌} (h₁ : (Φ.δ 1).app _ e.edge = (Φ _⦋0⦌).σ 0 a)
    (h₀ : (Φ.δ 0).app _ e.edge = (Φ _⦋0⦌).σ 0 b) (he : U.IsInvertibleEdge (ev.app _ e.edge)) :
    IsInvertibleEdge e := by
  let z : (arrowsBetween Φ a b : SSet.{u}) _⦋1⦌ :=
    ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) (Prod.ext h₁ h₀)⟩
  exact isInvertibleEdge_of_edge_eq (f := (SSet.Edge.mk' z).map (arrowsBetween Φ a b).ι) rfl
    ((hev a b (SSet.Edge.mk' z) ((isInvertibleEdge_iff_edge _).2 he)).map _)

/-- A morphism `ψ : L ⟶ N` of arrows is *exact* for the underlying objects `ev` of arrows if, side
by side with a morphism to the identity of the last end of `N` that is invertible on underlying
objects, it gives such a morphism. -/
def IsExactMorphism {U : SSet.{u}} (ev : Φ _⦋1⦌ ⟶ U) (ψ : Φ _⦋1⦌ _⦋1⦌) : Prop :=
  ∀ E : Φ _⦋2⦌ _⦋1⦌, (Φ.δ 2).app _ E = ψ →
    (Φ _⦋2⦌).δ 0 E = (Φ.σ 1).app _ ((Φ _⦋1⦌).δ 0 ψ) →
      (Φ.δ 0).app _ ((Φ.δ 0).app _ E) = (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)) →
        U.IsInvertibleEdge (ev.app _ ((Φ.δ 0).app _ E)) →
          U.IsInvertibleEdge (ev.app _ ((Φ.δ 1).app _ E))

/-- **Descent along exact morphisms**: if `ψ : L ⟶ N` is exact and `L` has a right adjoint, then so
has `N`. -/
theorem IsExactMorphism.hasRightAdjointArrow (hΦ : IsSegalFamily Φ) (hr : HasRealisations Φ)
    (h : IsCartesianFibration (segalFamilyEnds Φ)) {U : SSet.{u}} [SSet.Quasicategory U]
    {ev : Φ _⦋1⦌ ⟶ U}
    (hev : ∀ a b, IsConservative ((arrowsBetween Φ a b).ι ≫ ev))
    (hev' : ∀ ψ : Φ _⦋1⦌ _⦋1⦌, SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ →
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ))) {ψ : Φ _⦋1⦌ _⦋1⦌}
    (hψ : IsExactMorphism ev ψ) (hL : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 ψ)) :
    HasRightAdjointArrow ((Φ _⦋1⦌).δ 0 ψ) := by
  obtain ⟨K, hK⟩ := exists_companion_isCartesianEdge hΦ h 1 ((Φ.δ 0).app _ ψ)
  obtain ⟨K'⟩ := nonempty_companion hΦ h 0 ((Φ.δ 0).app _ ψ)
  have hN : (Φ.δ 0).app _ K.arrow = (Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ) :=
    K.ends_arrow.2.trans (SSet.δ_naturality_apply _ _ _).symm
  -- the composite of `L` and the companion
  obtain ⟨P, hP₂, hP₀⟩ := hΦ.exists_composite
    (f := (Φ _⦋1⦌).δ 1 ψ) (g := K.arrow) ((SSet.δ_naturality_apply _ _ _).trans K.ends_arrow.1.symm)
  obtain ⟨γ, hγ⟩ := hΦ.exists_isBeside (x := P) (y := (Φ.σ 1).app _ ((Φ _⦋1⦌).δ 0 ψ)) (α := ψ)
    (β := K.counit) K.ends_counit.1.symm hP₂.symm (app_map_map_eq_self (by decide) _).symm
    (K.δ_one_counit.trans hP₀.symm) (K.δ_zero_counit.trans ((congrArg _ hN).trans
      (app_map_map_eq (by decide) _)))
  have hevγ : U.IsInvertibleEdge (ev.app _ γ) := by
    obtain ⟨E, -, hE₀, hE₂, hEc, rfl⟩ := id hγ
    exact hψ E hE₂ hE₀ (hEc ▸ K.ends_counit.2.trans
      (congrArg _ (SSet.δ_naturality_apply _ _ _).symm))
        (hEc ▸ (isInvertibleEdge_iff_edge _).1 (hev' _ hK))
  -- the restriction of `N`
  obtain ⟨χ, hχ₀, hχp, hχ⟩ := h.2 ((Φ _⦋1⦌).δ 0 ψ)
    ((Φ.δ 1).app _ ψ, (Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ ((Φ _⦋1⦌).δ 0 ψ)))
    (Prod.ext (SSet.δ_naturality_apply _ _ _).symm (SSet.δ_comp_σ_self_apply 0 _))
  rw [← isCartesianEdge_iff_isCoCartesianEdge_op] at hχ
  obtain ⟨T, hT₀, hT₁, hT⟩ := IsCartesianEdge.exists_two_simplex hχ γ
    (hγ.target.2.2.trans ((app_map_map_eq_self (by decide) _).trans hχ₀.symm))
    (((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ ψ), (Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).σ 0 ((Φ.δ 0).app _ K.arrow))) :
      (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋2⦌)
    ((congrArg₂ Prod.mk (SSet.δ_comp_σ_self_apply (S := Φ _⦋0⦌) (0 : Fin 2) _)
      ((SSet.δ_comp_σ_self_apply (S := Φ _⦋0⦌) (0 : Fin 2) _).trans (congrArg _ hN))).trans
        hχp.symm)
    (Prod.ext ((SSet.δ_comp_σ_succ_apply (0 : Fin 2) _).trans hγ.ends.2.1.symm)
      ((SSet.δ_comp_σ_succ_apply (0 : Fin 2) _).trans (hγ.ends.2.2.trans (K.ends_counit.2.trans
        (congrArg _ K.ends_arrow.2.symm))).symm))
  let η : SSet.Edge ((Φ.δ 1).app _ P) ((Φ _⦋1⦌).δ 1 χ) := SSet.Edge.mk ((Φ _⦋1⦌).δ 2 T)
    ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) T).symm.trans
      ((congrArg _ hT₁).trans hγ.source.2.2))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).trans
      (congrArg _ hT₀))
  have hη : IsInvertibleEdge η := isInvertibleEdge_of_underlying hev η
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg (fun x => (Φ _⦋0⦌).δ 2 x.1) hT).trans
      (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _)))
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg (fun x => (Φ _⦋0⦌).δ 2 x.2) hT).trans
      ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
        (congrArg _ (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _))))) (by
    have h₃ := (isInvertibleEdge_δ_two_iff (ev.app _ T) (by
      rw [← SSet.δ_naturality_apply, hT₀]
      exact (isInvertibleEdge_iff_edge _).1 (hev' _ hχ))).2 (by
        rwa [← SSet.δ_naturality_apply, hT₁])
    rwa [← SSet.δ_naturality_apply] at h₃)
  have hR := HasRightAdjointArrow.of_isInvertibleEdge η hη (hasRightAdjointArrow_of_triangle hΦ P
    (hP₂.symm ▸ hL) (hP₀.symm ▸ K.hasRightAdjointArrow hΦ K'))
  have hN' := hasRightAdjointArrow_of_isCartesianEdge hΦ hr h ev hev hev' χ hχ
    (by rw [hχ₀]; exact congrArg Prod.snd hχp) hR
  rwa [hχ₀] at hN'

end Supplements

end
