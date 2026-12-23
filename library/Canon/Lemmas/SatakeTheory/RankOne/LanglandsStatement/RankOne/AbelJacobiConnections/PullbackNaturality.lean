import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctorSheaf
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.BaseChange
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.ConnectionDifference

/-!
# The pullback of connections commutes with base change

Pulling a connection back along `f × 1` and changing the base along `g : T' ⟶ T` commute, and a
connection along `X` is determined by its base changes to an open cover.

## Main results

* `ClassicalLanglands.IsPullbackConnection.isHorizontal`: the pullbacks are base changes.
* `ClassicalLanglands.eq_of_isHorizontal_cover`: locality on the base.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- Pulling back a linear combination. -/
private theorem map_sum_smul {R R' M M' I : Type*} [CommRing R] [CommRing R'] [AddCommGroup M]
    [AddCommGroup M'] [Module R M] [Module R' M'] [Fintype I] (χ : M →+ M') (σ : R →+* R')
    (hχ : ∀ (r : R) (x : M), χ (r • x) = σ r • χ x) (c : I → R) (x : I → M) {c' : I → R'}
    {x' : I → M'} (hc : ∀ i, σ (c i) = c' i) (hx : ∀ i, χ (x i) = x' i) :
    χ (∑ i, c i • x i) = ∑ i, c' i • x' i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hχ, hc, hx]

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} {b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G} [IsOpenImmersion j₀.left]
  {h₀ : chartPoint k B₀ j₀ = 1} {X : Over (Spec (CommRingCat.of k))} {f : X ⟶ G}
  {T T' : Over (Spec (CommRingCat.of k))} {g : T' ⟶ T}
  {L : (G ⊗ T).left.Modules} {L' : (G ⊗ T').left.Modules}
  {N : (X ⊗ T).left.Modules} {N' : (X ⊗ T').left.Modules}
  {φ : L ⟶ (Scheme.Modules.pushforward (f ▷ T).left).obj N}
  {φ' : L' ⟶ (Scheme.Modules.pushforward (f ▷ T').left).obj N'}
  {ψ : L ⟶ (Scheme.Modules.pushforward (G ◁ g).left).obj L'}
  {χ : N ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj N'}

omit [GrpObj G] in
/-- The preimages along the two ways round the square of maps. -/
theorem preimage_whisker_exchange (W : (G ⊗ T).left.Opens) :
    (X ◁ g).left ⁻¹ᵁ ((f ▷ T).left ⁻¹ᵁ W) ≤ (f ▷ T').left ⁻¹ᵁ ((G ◁ g).left ⁻¹ᵁ W) :=
  fun z hz => by
    have h : ((X ◁ g) ≫ f ▷ T).left z ∈ W := hz
    rw [whisker_exchange] at h
    exact h

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit [GrpObj G] in
/-- The square of maps of sheaves on restricted sections. -/
theorem pushApp_res_pushApp
    (hcomm : ∀ (W : (G ⊗ T).left.Opens) (s : Γ(L, W)),
      pushApp (X ◁ g).left χ _ (pushApp (f ▷ T).left φ W s) =
        N'.res (preimage_whisker_exchange W)
          (pushApp (f ▷ T').left φ' _ (pushApp (G ◁ g).left ψ W s)))
    {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens} (hV : V ≤ (f ▷ T).left ⁻¹ᵁ W)
    (s : Γ(L, W)) :
    pushApp (X ◁ g).left χ V (N.res hV (pushApp (f ▷ T).left φ W s)) =
      N'.res (((X ◁ g).left.preimage_mono hV).trans (preimage_whisker_exchange W))
        (pushApp (f ▷ T').left φ' _ (pushApp (G ◁ g).left ψ W s)) :=
  (res_app_pushforward (X ◁ g).left χ hV _).symm.trans
    ((congrArg (N'.res _) (hcomm W s)).trans (res_res _ _ _))

variable {C : ConnectionAlong (fst G T) (snd G T) L}
  {C' : ConnectionAlong (fst X T) (snd X T) N}
  {D : ConnectionAlong (fst G T') (snd G T') L'}
  {D' : ConnectionAlong (fst X T') (snd X T') N'}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- **The pullback commutes with base change.** -/
theorem IsPullbackConnection.isHorizontal (hC : IsPullbackConnection b j₀ h₀ f φ C C')
    (hD : IsPullbackConnection b j₀ h₀ f φ' D D') (hL : L.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction (f ▷ T).left).homEquiv L N).symm φ)]
    (hψ : ∀ (l : Fin n) (W : (G ⊗ T).left.Opens) (s : Γ(L, W)),
      pushApp (G ◁ g).left ψ W ((cotangentFrame b j₀ h₀).frameAct C l W s) =
        (cotangentFrame b j₀ h₀).frameAct D l _ (pushApp (G ◁ g).left ψ W s))
    (hcomm : ∀ (W : (G ⊗ T).left.Opens) (s : Γ(L, W)),
      pushApp (X ◁ g).left χ _ (pushApp (f ▷ T).left φ W s) =
        N'.res (preimage_whisker_exchange W)
          (pushApp (f ▷ T').left φ' _ (pushApp (G ◁ g).left ψ W s))) :
    IsHorizontal C' D' (X ◁ g) (whiskerLeft_fst X g) χ := by
  obtain ⟨C₀, hone, huniv⟩ := exists_connectionAlong_unit X T
  obtain ⟨C₀', hone', huniv'⟩ := exists_connectionAlong_unit X T'
  have hleibniz : ∀ (U : X.left.Opens) (V : (X ⊗ T).left.Opens)
      (h : V ≤ (fst X T).left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T).left, V)),
      functionAct C₀ h P (r * r') = functionAct C₀ h P r * r' + r * functionAct C₀ h P r' :=
    fun U V h P r r' => huniv C₀ U V h P r r'
  have hleibniz' : ∀ (U : X.left.Opens) (V : (X ⊗ T').left.Opens)
      (h : V ≤ (fst X T').left ⁻¹ᵁ U) (P : vectorFields X U) (r r' : Γ((X ⊗ T').left, V)),
      functionAct C₀' h P (r * r') = functionAct C₀' h P r * r' + r * functionAct C₀' h P r' :=
    fun U V h P r r' => huniv' C₀' U V h P r r'
  refine ⟨⟨g, whiskerLeft_snd X g⟩, fun U V hV P s => ?_⟩
  change pushApp (X ◁ g).left χ V (C'.act hV P s) = D'.act _ P (pushApp (X ◁ g).left χ V s)
  choose U₀ hxU e he using fun x => hL.exists_isGenerator (X := (G ⊗ T).left) x
  refine eq_of_res_eq_cover (fun x => (X ◁ g).left ⁻¹ᵁ ((f ▷ T).left ⁻¹ᵁ U₀ x))
    (fun z => ⟨(f ▷ T).left ((X ◁ g).left z), hxU ((f ▷ T).left ((X ◁ g).left z))⟩)
    fun x V' l hx => ?_
  let V₁ : (X ⊗ T).left.Opens := V ⊓ (f ▷ T).left ⁻¹ᵁ U₀ x
  have h₁ : V₁ ≤ (fst X T).left ⁻¹ᵁ U := inf_le_left.trans hV
  have hV' : V' ≤ (X ◁ g).left ⁻¹ᵁ V₁ := fun z hz => ⟨l hz, hx hz⟩
  have hres : ∀ y : Γ(N, V), N'.res l (pushApp (X ◁ g).left χ V y) =
      N'.res hV' (pushApp (X ◁ g).left χ V₁ (N.res inf_le_left y)) := fun y =>
    ((congrArg (N'.res hV') (res_app_pushforward (X ◁ g).left χ _ y).symm).trans
      (res_res _ _ _)).symm
  refine Eq.trans ?_ (D'.act_map _ l P _).symm
  refine ((hres _).trans (congrArg (fun y => N'.res hV' (pushApp (X ◁ g).left χ V₁ y))
    (C'.act_map hV inf_le_left P s))).trans ?_
  refine Eq.trans ?_ (congrArg (D'.act _ P) (hres s)).symm
  -- on multiples of a pushed generator
  obtain ⟨r, hr⟩ := (isGenerator_app_of_adjoint_isIso (f ▷ T).left φ hL (he x) V₁ inf_le_right).2
    (N.res inf_le_left s)
  dsimp only at hr
  change N'.res hV' (pushApp (X ◁ g).left χ V₁ (C'.act h₁ P (N.res inf_le_left s))) = _
  rw [← hr]
  let W' := (X ◁ g).left ⁻¹ᵁ V₁
  have hfst' : W' ≤ (fst X T').left ⁻¹ᵁ U := le_preimage_fst_of_le g h₁ le_rfl
  have hgen : pushApp (X ◁ g).left χ V₁
      (C'.act h₁ P (N.res inf_le_right (pushApp (f ▷ T).left φ (U₀ x) (e x)))) =
      D'.act hfst' P (pushApp (X ◁ g).left χ V₁
        (N.res inf_le_right (pushApp (f ▷ T).left φ (U₀ x) (e x)))) := by
    refine (congrArg (pushApp (X ◁ g).left χ V₁) (hC h₁ inf_le_right P (e x))).trans ?_
    refine Eq.trans ?_ (congrArg (D'.act hfst' P)
      (pushApp_res_pushApp hcomm inf_le_right (e x))).symm
    refine Eq.trans ?_ (hD hfst' _ P _).symm
    exact map_sum_smul (pushApp (X ◁ g).left χ V₁) (pullSection (X ◁ g) (le_refl W'))
      (fun a y => (app_smul_pushforward (X ◁ g).left χ a y).trans (congrArg (· • _)
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (X ◁ g).left) a))) _ _
      (fun i => pullSection_comp (X ◁ g) (fst X T) (whiskerLeft_fst X g) h₁ _ hfst' _)
      (fun i => (pushApp_res_pushApp hcomm inf_le_right _).trans
        (congrArg (fun y => N'.res _ (pushApp (f ▷ T').left φ' _ y)) (hψ i (U₀ x) (e x))))
  have key : pushApp (X ◁ g).left χ V₁ (C'.act h₁ P
      (r • N.res inf_le_right (pushApp (f ▷ T).left φ (U₀ x) (e x)))) =
      D'.act hfst' P (pushApp (X ◁ g).left χ V₁
        (r • N.res inf_le_right (pushApp (f ▷ T).left φ (U₀ x) (e x)))) := by
    refine (congrArg (pushApp (X ◁ g).left χ V₁) (huniv C' U V₁ h₁ P r _)).trans ?_
    refine Eq.trans ?_ (congrArg (D'.act hfst' P)
      (app_smul_pushforward (X ◁ g).left χ r _)).symm
    refine Eq.trans ?_ (huniv' D' U W' hfst' P _ _).symm
    refine (map_add _ _ _).trans (congrArg₂ (· + ·) ((app_smul_pushforward _ χ _ _).trans
      (congrArg (· • _) ?_)) ((app_smul_pushforward _ χ _ _).trans (congrArg (_ • ·) hgen)))
    have e₁ := functionAct_baseChange g C₀ C₀' hleibniz hleibniz' hone hone' P h₁ (le_refl W') r
    have happ : ∀ a, (X ◁ g).left.app V₁ a = pullSection (X ◁ g) (le_refl W') a := fun a =>
      ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (X ◁ g).left) a
    exact (happ _).trans (e₁.symm.trans (congrArg (functionAct C₀' hfst' P) (happ r).symm))
  exact (congrArg (N'.res hV') key).trans (D'.act_map hfst' hV' P _)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- **Connections with the same base changes to an open cover are equal.** -/
theorem eq_of_isHorizontal_cover {κ : Type u} {V : κ → Over (Spec (CommRingCat.of k))}
    (j : ∀ i, V i ⟶ T) [∀ i, IsOpenImmersion (j i).left]
    (hcov : ⨆ i, (j i).left.opensRange = ⊤) (hN : N.IsInvertible)
    {N₁ : ∀ i, (X ⊗ V i).left.Modules}
    (χ₁ : ∀ i, N ⟶ (Scheme.Modules.pushforward (X ◁ j i).left).obj (N₁ i))
    [∀ i, IsIso (((pullbackPushforwardAdjunction (X ◁ j i).left).homEquiv N (N₁ i)).symm (χ₁ i))]
    {D₁ : ∀ i, ConnectionAlong (fst X (V i)) (snd X (V i)) (N₁ i)}
    {C₁ C₂ : ConnectionAlong (fst X T) (snd X T) N}
    (h₁ : ∀ i, IsHorizontal C₁ (D₁ i) (X ◁ j i) (whiskerLeft_fst X (j i)) (χ₁ i))
    (h₂ : ∀ i, IsHorizontal C₂ (D₁ i) (X ◁ j i) (whiskerLeft_fst X (j i)) (χ₁ i)) :
    C₁ = C₂ := by
  obtain ⟨ω, hform, hω⟩ := exists_isFormAlong_act_eq hN C₁ C₂
  have hzero : ∀ {U : X.left.Opens} {W : (X ⊗ T).left.Opens} (h : W ≤ (fst X T).left ⁻¹ᵁ U)
      (P : vectorFields X U), ω h P = 0 := fun {U W} h P => by
    refine Scheme.eq_of_app_eq_of_iSup_opensRange (fun i => (X ◁ j i).left)
      (iSup_opensRange_whiskerLeft j hcov) fun i => ?_
    rw [map_zero]
    refine eq_zero_of_forall_smul_eq_zero
      ((hN.pullback (X ◁ j i).left).of_iso (asIso
        (((pullbackPushforwardAdjunction (X ◁ j i).left).homEquiv N (N₁ i)).symm (χ₁ i))))
      fun W' l s => ?_
    choose U₀ hxU e he using fun z => hN.exists_isGenerator (X := (X ⊗ T).left) z
    refine eq_of_res_eq_cover (fun z => (X ◁ j i).left ⁻¹ᵁ U₀ z)
      (fun z => ⟨(X ◁ j i).left z, hxU ((X ◁ j i).left z)⟩) fun z W'' l' hz => ?_
    let W₁ : (X ⊗ T).left.Opens := W ⊓ U₀ z
    obtain ⟨r, hr⟩ := (isGenerator_app_of_adjoint_isIso (X ◁ j i).left (χ₁ i) hN (he z) W'' hz).2
      ((N₁ i).res l' s)
    dsimp only at hr
    have hW : W'' ≤ (X ◁ j i).left ⁻¹ᵁ W₁ := fun y hy => ⟨l (l' hy), hz hy⟩
    let u : Γ(N, W₁) := N.res inf_le_right (e z)
    have e₁ : (ω (inf_le_left.trans h) P : Γ((X ⊗ T).left, W₁)) • u =
        C₂.act (inf_le_left.trans h) P u - C₁.act (inf_le_left.trans h) P u :=
      eq_sub_of_add_eq' (hω (inf_le_left.trans h) P u).symm
    have e₂ : pushApp (X ◁ j i).left (χ₁ i) W₁
        (C₂.act (inf_le_left.trans h) P u - C₁.act (inf_le_left.trans h) P u) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.2 (((h₂ i).2 U W₁ (inf_le_left.trans h) P u).trans
        ((h₁ i).2 U W₁ (inf_le_left.trans h) P u).symm))
    have hu : (N₁ i).res hW (pushApp (X ◁ j i).left (χ₁ i) W₁ u) =
        (N₁ i).res hz (pushApp (X ◁ j i).left (χ₁ i) (U₀ z) (e z)) :=
      (congrArg ((N₁ i).res hW) (res_app_pushforward _ (χ₁ i) _ (e z)).symm).trans (res_res _ _ _)
    have e₃ : pullSection (X ◁ j i) hW (ω (inf_le_left.trans h) P) •
        (N₁ i).res hz (pushApp (X ◁ j i).left (χ₁ i) (U₀ z) (e z)) = 0 := by
      have e₄ := congrArg ((N₁ i).res hW)
        ((app_smul_pushforward (X ◁ j i).left (χ₁ i) _ u).symm.trans
          ((congrArg (pushApp (X ◁ j i).left (χ₁ i) W₁) e₁).trans e₂))
      exact ((congrArg (_ • ·) hu.symm).trans (res_smul hW _ _).symm).trans
        (e₄.trans (map_zero ((N₁ i).presheaf.map (homOfLE hW).op).hom))
    refine (res_smul l' _ s).trans (Eq.trans ?_ (map_zero _).symm)
    rw [← hr, smul_smul, mul_comm, ← smul_smul]
    refine (congrArg (r • ·) ((congrArg (· • _) ?_).trans e₃)).trans (smul_zero r)
    rw [← hform.res h inf_le_left P]
    exact ((restrictSections_restrictSections (X ⊗ V i) _ _ _).trans
      (congrArg (restrictSections (X ⊗ V i) _)
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (X ◁ j i).left) _))).trans
      ((InvariantFrame.map_pullSection (X ◁ j i) le_rfl _ _).trans
        (InvariantFrame.pullSection_restrictSections (X ◁ j i) inf_le_left hW _).symm)
  have e₂ : @C₁.act = @C₂.act := by
    funext U W h
    refine AddMonoidHom.ext fun P => AddMonoidHom.ext fun s => ?_
    rw [hω h P s, hzero, zero_smul, add_zero]
  cases C₁
  cases C₂
  cases e₂
  rfl

end SatakeTheory.RankOne.ClassicalLanglands

end
