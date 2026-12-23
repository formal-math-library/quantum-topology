/-
Transport of convolutions through derived pullback.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Square
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Pullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackExternal

/-!
# Transport and convolution, through derived pullback

Along a morphism that identifies the rings of functions transport is derived pullback.  So it
commutes with derived tensor products and with twists because derived pullback does, and hence,
with the exchange of the Čech systems, with convolution.

## Main results

* `KernelCalculus.KhovanovStudies.KernelAmbient.nonempty_transport_tensor`
* `KernelCalculus.KhovanovStudies.KernelAmbient.nonempty_transport_twist`
* `KernelCalculus.KhovanovStudies.KernelAmbient.nonempty_transport_convolution`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits TensorProduct AlgebraicGeometry

open GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram GradedRingDiagram.Map

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelAmbient

variable {P Q R P' Q' R' : Type} [Preorder P] [Preorder Q] [Preorder R] [Preorder P'] [Preorder Q']
  [Preorder R'] {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}
  {X' : GradedRingDiagram P'} {Y' : GradedRingDiagram Q'} {Z' : GradedRingDiagram R'}
  {φ : Map X' X} {ψ : Map Y' Y} {χ : Map Z' Z} (hφ : φ.IsReindexing) (hψ : ψ.IsReindexing)
  (hχ : χ.IsReindexing)

/-- Transport is derived pullback. -/
def transportIsoPullback : hφ.transport ≅ derivedPullback φ :=
  (derivedPullbackIsoRestrict φ hφ.bijective_app).symm

/-- **Derived tensor products commute with transport.** -/
theorem nonempty_transport_tensor (A B : DerivedCategory X.Modules) :
    Nonempty (hφ.transport.obj (((derivedTensor X).obj A).obj B) ≅
      ((derivedTensor X').obj (hφ.transport.obj A)).obj (hφ.transport.obj B)) :=
  ⟨(transportIsoPullback hφ).app _ ≪≫ ((derivedPullbackTensorIso φ).app A).app B ≪≫
    ((derivedTensor X').mapIso ((transportIsoPullback hφ).app A).symm).app _ ≪≫
    ((derivedTensor X').obj _).mapIso ((transportIsoPullback hφ).app B).symm⟩

/-- **Twists commute with transport.** -/
theorem nonempty_transport_twist (m : ℤ) (K : DerivedCategory X.Modules) :
    Nonempty (hφ.transport.obj ((X.derivedTwist m).obj K) ≅
      (X'.derivedTwist m).obj (hφ.transport.obj K)) :=
  ⟨(transportIsoPullback hφ).app _ ≪≫ (derivedTwistPullbackIso φ m).app K ≪≫
    (X'.derivedTwist m).mapIso ((transportIsoPullback hφ).app K).symm⟩

section Pushforward

variable {ι : Type} (pos : Finset ι → P')
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

include hφ hψ in
theorem site_map_siteHom {U U' : P'} (h : U ≤ U') {A B : Y'.Site} (f : A ⟶ B) :
    (hφ.prodMap hψ).site.map (siteHom (X := X') h f) =
      siteHom (X := X) (φ.base_monotone h) (hψ.site.map f) := by
  refine Subtype.ext (((hφ.prodMap hψ).bijective_app (U', B.pos)).1 ?_)
  refine ((Map.prodMap φ ψ).siteFunctor_map_app (hφ.prodMap hψ).bijective_app
    (siteHom (X := X') h f)).trans ?_
  refine Eq.trans ?_ (prodMap_app_tmul φ ψ (U', B.pos) 1 (hψ.site.map f).1).symm
  exact (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one _) (ψ.siteFunctor_map_app hψ.bijective_app f)).symm

/-- The Čech systems of transported modules are the transported systems. -/
def cechSystemIso :
    (hφ.prodMap hψ).restriction ⋙ sndSystem (X := X') (Y := Y') pos hpos ≅
      sndSystem (X := X) (Y := Y) (fun T => φ.base (pos T))
          (fun hS h => φ.base_monotone (hpos hS h)) ⋙
        (Functor.whiskeringRight _ _ _).obj hψ.restriction :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun S => ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun hS => ?_)
        exact congrArg (fun g => M.obj.map g (x hS)) (site_map_siteHom hφ hψ le_rfl f)))
      fun {S T} h => by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
        (LinearMap.ext fun x => funext fun hT => ?_)))
      by_cases hS : S.Nonempty
      · refine (sndTrans_apply pos hpos ((hφ.prodMap hψ).restriction.obj M) (leOfHom h) hS hT.down
          A x).trans ?_
        refine Eq.trans ?_ (sndTrans_apply (fun T => φ.base (pos T))
          (fun hS h => φ.base_monotone (hpos hS h)) M (leOfHom h) hS hT.down
          (hψ.site.obj A) x).symm
        refine congrArg (fun g => M.obj.map g (sndAt (pos := pos) x hS)) ?_
        rw [← CategoryTheory.Functor.map_id hψ.site]
        exact site_map_siteHom hφ hψ _ _
      · exact (sndTrans_apply_of_empty pos hpos ((hφ.prodMap hψ).restriction.obj M) (leOfHom h)
          hS hT.down A x).trans (sndTrans_apply_of_empty (fun T => φ.base (pos T))
            (fun hS h => φ.base_monotone (hpos hS h)) M (leOfHom h) hS hT.down
            (hψ.site.obj A) x).symm)
    fun {M N} α => NatTrans.ext <| funext fun S => ObjectProperty.hom_ext _ <| NatTrans.ext <|
      funext fun A => ModuleCat.hom_ext <| LinearMap.ext fun x => rfl

end Pushforward

section Čech

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {W W' : GradedRingDiagram {s : Finset ι // s.Nonempty}} {θ : Map W' W}
  (hθ : θ.IsReindexing)

/-- Pushforwards along projections commute with transport that keeps the charts. -/
theorem nonempty_transport_pushforward (hb : θ.base = id)
    (A : DerivedCategory (W.prod Y).Modules) :
    Nonempty (hψ.transport.obj ((derivedPushforwardSnd W Y).obj A) ≅
      (derivedPushforwardSnd W' Y').obj ((hθ.prodMap hψ).transport.obj A)) := by
  obtain ⟨b, m, a, n, e⟩ := θ
  obtain rfl : b = id := hb
  exact ⟨((AlternatingCech.descendTotalOnSquareIso
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (cechSystemIso hθ hψ chartPos fun hS h => chartPos_mono hS h)).app A).symm⟩

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- Morphisms of the three factors commute with the projection to the first two. -/
theorem comp_proj_first (φ : Map X' X) (θ : Map W' W) (χ : Map Z' Z) :
    (prodMap θ (prodMap φ χ)).comp (proj₁₂ X W Z) =
      (proj₁₂ X' W' Z').comp (prodMap φ θ) :=
  ext_of_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext'
    fun (a : X.ring (φ.base U.2.1)) (b : W.ring (θ.base U.1)) => by
    show (prodMap θ (prodMap φ χ)).app U
        (((1 : W.ring (θ.base U.1)) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] (1 : Z.ring (χ.base U.2.2)))) *
          (b ⊗ₜ[ℂ] ((1 : X.ring (φ.base U.2.1)) ⊗ₜ[ℂ] (1 : Z.ring (χ.base U.2.2))))) =
      (proj₁₂ X' W' Z').app U ((prodMap φ θ).app (U.2.1, U.1) (a ⊗ₜ[ℂ] b))
    rw [prodMap_app_tmul φ θ (U.2.1, U.1) a b]
    show _ = ((1 : W'.ring U.1) ⊗ₜ[ℂ] (φ.app U.2.1 a ⊗ₜ[ℂ] (1 : Z'.ring U.2.2))) *
      (θ.app U.1 b ⊗ₜ[ℂ] ((1 : X'.ring U.2.1) ⊗ₜ[ℂ] (1 : Z'.ring U.2.2)))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    refine (prodMap_app_tmul θ (prodMap φ χ) U b _).trans ?_
    refine congrArg (θ.app U.1 b ⊗ₜ[ℂ] ·) ?_
    exact (prodMap_app_tmul φ χ U.2 a 1).trans (congrArg (φ.app U.2.1 a ⊗ₜ[ℂ] ·) (map_one _))

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- Morphisms of the three factors commute with the projection to the last two. -/
theorem comp_proj_last (φ : Map X' X) (θ : Map W' W) (χ : Map Z' Z) :
    (prodMap θ (prodMap φ χ)).comp (proj₂₃ X W Z) =
      (proj₂₃ X' W' Z').comp (prodMap θ χ) :=
  ext_of_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext'
    fun (b : W.ring (θ.base U.1)) (c : Z.ring (χ.base U.2.2)) => by
    show (prodMap θ (prodMap φ χ)).app U
        ((b ⊗ₜ[ℂ] ((1 : X.ring (φ.base U.2.1)) ⊗ₜ[ℂ] (1 : Z.ring (χ.base U.2.2)))) *
          ((1 : W.ring (θ.base U.1)) ⊗ₜ[ℂ] ((1 : X.ring (φ.base U.2.1)) ⊗ₜ[ℂ] c))) =
      (proj₂₃ X' W' Z').app U ((prodMap θ χ).app (U.1, U.2.2) (b ⊗ₜ[ℂ] c))
    rw [prodMap_app_tmul θ χ (U.1, U.2.2) b c]
    show _ = (θ.app U.1 b ⊗ₜ[ℂ] ((1 : X'.ring U.2.1) ⊗ₜ[ℂ] (1 : Z'.ring U.2.2))) *
      ((1 : W'.ring U.1) ⊗ₜ[ℂ] ((1 : X'.ring U.2.1) ⊗ₜ[ℂ] χ.app U.2.2 c))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    refine (prodMap_app_tmul θ (prodMap φ χ) U b _).trans ?_
    refine congrArg (θ.app U.1 b ⊗ₜ[ℂ] ·) ?_
    exact (prodMap_app_tmul φ χ U.2 1 c).trans (congrArg (· ⊗ₜ[ℂ] χ.app U.2.2 c) (map_one _))

/-- **Convolution commutes with transport.** -/
theorem nonempty_transport_convolution (hb : θ.base = id)
    (B : DerivedCategory (W.prod Z).Modules) (A : DerivedCategory (X.prod W).Modules) :
    Nonempty ((hφ.prodMap hχ).transport.obj (((convolution X W Z).obj B).obj A) ≅
      ((convolution X' W' Z').obj ((hθ.prodMap hχ).transport.obj B)).obj
        ((hφ.prodMap hθ).transport.obj A)) := by
  let h₃ := hθ.prodMap (hφ.prodMap hχ)
  let e₁ := (IsReindexing.derivedPullbackTransportIso h₃ (hφ.prodMap hθ) (proj₁₂ X W Z)
    (proj₁₂ X' W' Z') (comp_proj_first φ θ χ)).app A
  let e₂ := (IsReindexing.derivedPullbackTransportIso h₃ (hθ.prodMap hχ) (proj₂₃ X W Z)
    (proj₂₃ X' W' Z') (comp_proj_last φ θ χ)).app B
  obtain ⟨e₃⟩ := nonempty_transport_tensor h₃
    ((derivedPullback (proj₁₂ X W Z)).obj A) ((derivedPullback (proj₂₃ X W Z)).obj B)
  obtain ⟨e₄⟩ := nonempty_transport_pushforward (hφ.prodMap hχ) hθ hb
    (((derivedTensor (W.prod (X.prod Z))).obj ((derivedPullback (proj₁₂ X W Z)).obj A)).obj
      ((derivedPullback (proj₂₃ X W Z)).obj B))
  exact ⟨e₄ ≪≫ (derivedPushforwardSnd W' (X'.prod Z')).mapIso
    (e₃ ≪≫ ((derivedTensor (W'.prod (X'.prod Z'))).mapIso e₁.symm).app _ ≪≫
      ((derivedTensor (W'.prod (X'.prod Z'))).obj _).mapIso e₂.symm)⟩

end Čech

end KernelCalculus.KhovanovStudies.KernelAmbient

end
