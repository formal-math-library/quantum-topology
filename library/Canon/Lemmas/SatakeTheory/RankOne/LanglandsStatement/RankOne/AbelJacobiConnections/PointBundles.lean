import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.ConnectionUniversal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackNaturality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.TransitionSquare

/-!
# Bundles at the points of the base of a family on a group

For a module `M` on `G × B`, a map `f : X ⟶ G` and a point `y : T ⟶ B`, the pullback of `M` to
`X × T` is a pullback of that to `G × T`, compatibly with maps of points, and so are the pullbacks
of connections.

## Main definitions

* `ClassicalLanglands.curveBundle`: the pullback to `X × T`.
* `ClassicalLanglands.curveHom`: the map from the pullback to `G × T`.

## Main results

* `ClassicalLanglands.isHorizontal_curveTransition_comp`: base changes compose.
* `ClassicalLanglands.isHorizontal_curveBundle`: pullbacks of connections commute with maps of
  points.
* `ClassicalLanglands.isPullbackDerivative_ofConnection_iff`: horizontality on the frame.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {G B X T T' : Over (Spec (CommRingCat.of k))}

/-- The pullback of a module on `G × B` to `X × T` along a map `f` and a point `y`. -/
abbrev curveBundle (f : X ⟶ G) (M : (G ⊗ B).left.Modules) (y : T ⟶ B) : (X ⊗ T).left.Modules :=
  (Scheme.Modules.pullback ((f ▷ T).left ≫ (G ◁ y).left)).obj M

/-- It comes from the pullback to `G × T`. -/
def curveHom (f : X ⟶ G) (M : (G ⊗ B).left.Modules) (y : T ⟶ B) :
    (Scheme.Modules.pullback (G ◁ y).left).obj M ⟶
      (Scheme.Modules.pushforward (f ▷ T).left).obj (curveBundle f M y) :=
  transitionHom rfl M

/-- The adjoint of the map is an isomorphism. -/
instance isIso_curveHom (f : X ⟶ G) (M : (G ⊗ B).left.Modules) (y : T ⟶ B) :
    IsIso (((pullbackPushforwardAdjunction (f ▷ T).left).homEquiv _ _).symm (curveHom f M y)) :=
  isIso_transitionHom _ M

/-- The maps to `G × B` agree after a map of points. -/
theorem whiskerLeft_comp_curvePoint (f : X ⟶ G) {g : T' ⟶ T} {y : T ⟶ B} {y' : T' ⟶ B}
    (hg : g ≫ y = y') :
    (X ◁ g).left ≫ (f ▷ T).left ≫ (G ◁ y).left = (f ▷ T').left ≫ (G ◁ y').left := by
  simp only [← Over.comp_left]
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp, hg]

/-- The map of the bundles over a map of points. -/
def curveTransition (f : X ⟶ G) (M : (G ⊗ B).left.Modules) {g : T' ⟶ T} {y : T ⟶ B} {y' : T' ⟶ B}
    (hg : g ≫ y = y') :
    curveBundle f M y ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj (curveBundle f M y') :=
  transitionHom (whiskerLeft_comp_curvePoint f hg) M

/-- Its adjoint is an isomorphism. -/
instance isIso_curveTransition (f : X ⟶ G) (M : (G ⊗ B).left.Modules) {g : T' ⟶ T} {y : T ⟶ B}
    {y' : T' ⟶ B} (hg : g ≫ y = y') :
    IsIso (((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv _ _).symm
      (curveTransition f M hg)) :=
  isIso_transitionHom _ M

/-- The square of maps of products, on the underlying schemes. -/
theorem whisker_exchange_left (f : X ⟶ G) (g : T' ⟶ T) :
    (X ◁ g).left ≫ (f ▷ T).left = (f ▷ T').left ≫ (G ◁ g).left := by
  rw [← Over.comp_left, ← Over.comp_left, whisker_exchange]

/-- The map from the pullback to `G × T` on sections. -/
theorem pushApp_curveHom (f : X ⟶ G) {M : (G ⊗ B).left.Modules} {y : T ⟶ B}
    (W : (G ⊗ T).left.Opens) (s : Γ((Scheme.Modules.pullback (G ◁ y).left).obj M, W)) :
    pushApp (f ▷ T).left (curveHom f M y) W s =
      pushApp (f ▷ T).left (transitionHom rfl M) W s :=
  rfl

/-- The map over a map of points on sections. -/
theorem pushApp_curveTransition_eq (f : X ⟶ G) {M : (G ⊗ B).left.Modules} {g : T' ⟶ T}
    {y : T ⟶ B} {y' : T' ⟶ B} (hg : g ≫ y = y') (V : (X ⊗ T).left.Opens)
    (s : Γ(curveBundle f M y, V)) :
    pushApp (X ◁ g).left (curveTransition f M hg) V s =
      pushApp (X ◁ g).left (transitionHom (whiskerLeft_comp_curvePoint f hg) M) V s :=
  rfl

/-- The square of the maps commutes on sections. -/
theorem pushApp_curveTransition (f : X ⟶ G) {M : (G ⊗ B).left.Modules} (hM : M.IsInvertible)
    {g : T' ⟶ T} {y : T ⟶ B} {y' : T' ⟶ B} (hg : g ≫ y = y') (W : (G ⊗ T).left.Opens)
    (s : Γ((Scheme.Modules.pullback (G ◁ y).left).obj M, W)) :
    pushApp (X ◁ g).left (curveTransition f M hg) _ (pushApp (f ▷ T).left (curveHom f M y) W s) =
      (curveBundle f M y').res (preimage_whisker_exchange W)
        (pushApp (f ▷ T').left (curveHom f M y') _
          (pushApp (G ◁ g).left (transitionHom (whiskerLeft_comp_left hg) M) W s)) :=
  (((congrArg (pushApp (X ◁ g).left (curveTransition f M hg) _) (pushApp_curveHom f W s)).trans
    (pushApp_curveTransition_eq f hg _ _)).trans
      (pushApp_transitionHom_square M hM rfl (whiskerLeft_comp_left hg)
        (whiskerLeft_comp_curvePoint f hg) rfl (whisker_exchange_left f g) W
        (preimage_whisker_exchange W) s)).trans
    (congrArg ((curveBundle f M y').res (preimage_whisker_exchange W))
      (pushApp_curveHom (T := T') f _
        (pushApp (G ◁ g).left (transitionHom (whiskerLeft_comp_left hg) M) W s)).symm)

variable {T'' : Over (Spec (CommRingCat.of k))}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Horizontal maps over two maps of bases compose. -/
theorem IsHorizontal.comp_whiskerLeft {g : T' ⟶ T} {g' : T'' ⟶ T'}
    {N : (X ⊗ T).left.Modules} {N₁ : (X ⊗ T').left.Modules} {N₂ : (X ⊗ T'').left.Modules}
    {χ : N ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj N₁}
    {χ' : N₁ ⟶ (Scheme.Modules.pushforward (X ◁ g').left).obj N₂}
    {χ'' : N ⟶ (Scheme.Modules.pushforward (X ◁ (g' ≫ g)).left).obj N₂}
    {C : ConnectionAlong (fst X T) (snd X T) N} {C₁ : ConnectionAlong (fst X T') (snd X T') N₁}
    {C₂ : ConnectionAlong (fst X T'') (snd X T'') N₂}
    (hle : ∀ W : (X ⊗ T).left.Opens,
      (X ◁ (g' ≫ g)).left ⁻¹ᵁ W ≤ (X ◁ g').left ⁻¹ᵁ ((X ◁ g).left ⁻¹ᵁ W))
    (hcomp : ∀ (W : (X ⊗ T).left.Opens) (x : Γ(N, W)),
      pushApp (X ◁ (g' ≫ g)).left χ'' W x =
        N₂.res (hle W) (pushApp (X ◁ g').left χ' _ (pushApp (X ◁ g).left χ W x)))
    (h₁ : IsHorizontal C C₁ (X ◁ g) (whiskerLeft_fst X g) χ)
    (h₂ : IsHorizontal C₁ C₂ (X ◁ g') (whiskerLeft_fst X g') χ') :
    IsHorizontal C C₂ (X ◁ (g' ≫ g)) (whiskerLeft_fst X (g' ≫ g)) χ'' := by
  refine ⟨⟨g' ≫ g, whiskerLeft_snd X (g' ≫ g)⟩, fun U W hW P s => ?_⟩
  change pushApp (X ◁ (g' ≫ g)).left χ'' W (C.act hW P s) =
    C₂.act _ P (pushApp (X ◁ (g' ≫ g)).left χ'' W s)
  refine (hcomp W _).trans (Eq.trans ?_ (congrArg (C₂.act _ P) (hcomp W s)).symm)
  refine Eq.trans ?_ (C₂.act_map
    (le_preimage_fst_of_le g' (le_preimage_fst_of_le g hW le_rfl) le_rfl) (hle W) P _)
  exact congrArg (N₂.res (hle W))
    ((congrArg (pushApp (X ◁ g').left χ' _) (h₁.2 U W hW P s)).trans (h₂.2 U _ _ P _))

/-- The two ways of pulling back along composed maps of points. -/
theorem pushApp_curveTransition_comp {f : X ⟶ G} {M : (G ⊗ B).left.Modules} (hM : M.IsInvertible)
    {g : T' ⟶ T} {g' : T'' ⟶ T'} {y : T ⟶ B} {y' : T' ⟶ B} {y'' : T'' ⟶ B} (hg : g ≫ y = y')
    (hg' : g' ≫ y' = y'') (h : (g' ≫ g) ≫ y = y'') (W : (X ⊗ T).left.Opens)
    (hle : (X ◁ (g' ≫ g)).left ⁻¹ᵁ W ≤ (X ◁ g').left ⁻¹ᵁ ((X ◁ g).left ⁻¹ᵁ W))
    (hge : (X ◁ g').left ⁻¹ᵁ ((X ◁ g).left ⁻¹ᵁ W) ≤ (X ◁ (g' ≫ g)).left ⁻¹ᵁ W)
    (x : Γ(curveBundle f M y, W)) :
    pushApp (X ◁ (g' ≫ g)).left (curveTransition f M h) W x =
      (curveBundle f M y'').res hle (pushApp (X ◁ g').left (curveTransition f M hg') _
        (pushApp (X ◁ g).left (curveTransition f M hg) W x)) :=
  (pushApp_curveTransition_eq f h W x).trans (((res_self _).symm.trans
    ((res_res hge hle _).symm.trans
    (congrArg ((curveBundle f M y'').res hle) (pushApp_transitionHom_comp M hM
      (whiskerLeft_comp_curvePoint f hg) (whiskerLeft_comp_curvePoint f hg')
      (show (X ◁ g').left ≫ (X ◁ g).left = (X ◁ (g' ≫ g)).left by
        rw [← Over.comp_left, whiskerLeft_comp])
      (whiskerLeft_comp_curvePoint f h) W hge x).symm))).trans
    (congrArg ((curveBundle f M y'').res hle)
      ((congrArg (pushApp (X ◁ g').left (curveTransition f M hg') _)
        (pushApp_curveTransition_eq f hg W x)).trans
          (pushApp_curveTransition_eq f hg' _ _)).symm))

/-- The preimages along a composite and along the two maps. -/
theorem preimage_whiskerLeft_comp (g : T' ⟶ T) (g' : T'' ⟶ T') (W : (X ⊗ T).left.Opens) :
    (X ◁ (g' ≫ g)).left ⁻¹ᵁ W = (X ◁ g').left ⁻¹ᵁ ((X ◁ g).left ⁻¹ᵁ W) := by
  rw [whiskerLeft_comp]
  rfl

/-- Base changes along maps of points compose. -/
theorem isHorizontal_curveTransition_comp {f : X ⟶ G} {M : (G ⊗ B).left.Modules}
    (hM : M.IsInvertible) {g : T' ⟶ T} {g' : T'' ⟶ T'} {y : T ⟶ B} {y' : T' ⟶ B} {y'' : T'' ⟶ B}
    (hg : g ≫ y = y') (hg' : g' ≫ y' = y'') (h : (g' ≫ g) ≫ y = y'')
    {C : ConnectionAlong (fst X T) (snd X T) (curveBundle f M y)}
    {C₁ : ConnectionAlong (fst X T') (snd X T') (curveBundle f M y')}
    {C₂ : ConnectionAlong (fst X T'') (snd X T'') (curveBundle f M y'')}
    (h₁ : IsHorizontal C C₁ (X ◁ g) (whiskerLeft_fst X g) (curveTransition f M hg))
    (h₂ : IsHorizontal C₁ C₂ (X ◁ g') (whiskerLeft_fst X g') (curveTransition f M hg')) :
    IsHorizontal C C₂ (X ◁ (g' ≫ g)) (whiskerLeft_fst X (g' ≫ g)) (curveTransition f M h) :=
  IsHorizontal.comp_whiskerLeft (fun W => (preimage_whiskerLeft_comp g g' W).le)
    (fun W x => pushApp_curveTransition_comp hM hg hg' h W _
      (preimage_whiskerLeft_comp g g' W).ge x) h₁ h₂

variable [GrpObj G] {M : (G ⊗ B).left.Modules} {y : T ⟶ B} {y' : T' ⟶ B}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The pullback of derivatives along a frame is horizontality on the frame. -/
theorem isPullbackDerivative_ofConnection_iff [IsCommMonObj G] {F : InvariantFrame G}
    (hM : M.IsInvertible) {g : T' ⟶ T} (hg : g ≫ y = y')
    {C : ConnectionAlong (fst G T) (snd G T) ((Scheme.Modules.pullback (G ◁ y).left).obj M)}
    {D : ConnectionAlong (fst G T') (snd G T') ((Scheme.Modules.pullback (G ◁ y').left).obj M)} :
    IsPullbackDerivative g hg (FrameDerivative.ofConnection (F := F) C)
        (FrameDerivative.ofConnection D) ↔
      ∀ (l : Fin F.rank) (W : (G ⊗ T).left.Opens)
        (s : Γ((Scheme.Modules.pullback (G ◁ y).left).obj M, W)),
        pushApp (G ◁ g).left (transitionHom (whiskerLeft_comp_left hg) M) W (F.frameAct C l W s) =
          F.frameAct D l _
            (pushApp (G ◁ g).left (transitionHom (whiskerLeft_comp_left hg) M) W s) := by
  constructor
  · intro h l
    have := isIso_transitionHom (whiskerLeft_comp_left (A := G) hg) M
    obtain ⟨β, ⟨hβ, hhor⟩, -⟩ := existsUnique_derivative_pullback
      (φ := transitionHom (whiskerLeft_comp_left (A := G) hg) M) (hM.pullback _)
      (isSheafDerivation_globalDerivation (F.lift T' l))
      ((F.isLiftedField_lift T l).app_whiskerLeft (F.isLiftedField_lift T' l) g)
      (F.isDerivativeAlong_frameAct C l)
    choose U hxU e he using fun x => hM.exists_isGenerator (X := (G ⊗ B).left) x
    have hβD : β = F.frameAct D l := by
      refine hβ.eq_of_generators (F.isDerivativeAlong_frameAct D l)
        (U := fun x => (G ◁ y').left ⁻¹ᵁ U x) (fun x => ⟨(G ◁ y').left x, hxU _⟩)
        (fun x => pullbackSectionHom (G ◁ y').left M
          (le_refl ((G ◁ y').left ⁻¹ᵁ U x)) (e x))
        (fun x => (he x).pullbackSection _ hM.isQuasicoherent) fun x => ?_
      obtain ⟨c, hc⟩ := exists_eq_smul_pulledSection hM
        (FrameDerivative.ofConnection (F := F) C) l (he x)
      exact (value_pullbackSection_of_horizontal (whiskerLeft_comp_left hg) M hβ hhor (e x) c hc
        (preimage_le_preimage_whiskerLeft hg (U x))).trans (h l (U x) (e x) (he x) c hc).symm
    subst hβD
    exact hhor
  · intro h l U e _ c hc
    exact value_pullbackSection_of_horizontal (whiskerLeft_comp_left hg) M
      (F.isDerivativeAlong_frameAct D l) (h l) e c hc (preimage_le_preimage_whiskerLeft hg U)

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} {b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])}
  {j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G} [IsOpenImmersion j₀.left]
  {h₀ : chartPoint k B₀ j₀ = 1} {f : X ⟶ G}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- **Pullbacks of connections commute with maps of points.** -/
theorem isHorizontal_curveBundle [IsCommMonObj G] (hM : M.IsInvertible) {g : T' ⟶ T}
    (hg : g ≫ y = y')
    {C : ConnectionAlong (fst G T) (snd G T) ((Scheme.Modules.pullback (G ◁ y).left).obj M)}
    {C' : ConnectionAlong (fst X T) (snd X T) (curveBundle f M y)}
    {D : ConnectionAlong (fst G T') (snd G T') ((Scheme.Modules.pullback (G ◁ y').left).obj M)}
    {D' : ConnectionAlong (fst X T') (snd X T') (curveBundle f M y')}
    (hC : IsPullbackConnection b j₀ h₀ f (curveHom f M y) C C')
    (hD : IsPullbackConnection b j₀ h₀ f (curveHom f M y') D D')
    (h : IsPullbackDerivative g hg
      (FrameDerivative.ofConnection (F := cotangentFrame b j₀ h₀) C)
      (FrameDerivative.ofConnection D)) :
    IsHorizontal C' D' (X ◁ g) (whiskerLeft_fst X g) (curveTransition f M hg) :=
  hC.isHorizontal hD (hM.pullback _) ((isPullbackDerivative_ofConnection_iff hM hg).1 h)
    (pushApp_curveTransition f hM hg)

end SatakeTheory.RankOne.ClassicalLanglands

end
