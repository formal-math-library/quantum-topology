import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionTorsor
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.ConnectionDifference

/-!
# Connections on a family over an abelian variety and on its restriction to a curve

Let `X` be a curve mapping to an abelian variety `G` whose dimension is the genus, the image
generating the points of `G`. If a line bundle on `G × T` has a connection along `G`, its
connections correspond one to one to those of the pullback to `X × T` along `X`: both are torsors
under tuples of functions of `T`, compatibly.

## Main results

* `ClassicalLanglands.exists_connection_add_pullGlobal`: adding a tuple to a connection.
* `ClassicalLanglands.existsUnique_connection_of_isPullbackConnection`: the correspondence.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj CurveField
open AlgebraicSet (functionFieldAlgebra)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- Adding a tuple of functions of the base to the operators of a connection along the frame. -/
theorem exists_connection_add_pullGlobal {G T : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [IsCommMonObj G] (F : InvariantFrame G) {L : (G ⊗ T).left.Modules}
    (C : ConnectionAlong (fst G T) (snd G T) L) (θ : Fin F.rank → Γ(T.left, ⊤)) :
    ∃ C₂ : ConnectionAlong (fst G T) (snd G T) L, ∀ i W (s : Γ(L, W)),
      F.frameAct C₂ i W s = F.frameAct C i W s + pullGlobal W (θ i) • s := by
  let a : FrameDerivative F L := ⟨F.frameAct C, F.isDerivativeAlong_frameAct C, F.frameAct_comm C⟩
  obtain ⟨C₂, hC₂, -⟩ := F.existsUnique_connection (a.translate θ).op
    (a.translate θ).isDerivativeAlong (a.translate θ).comm
  exact ⟨C₂, fun i W s => DFunLike.congr_fun (congrFun (hC₂ i) W) s⟩

/-- Two connections along the frame differ by a tuple of functions of the base. -/
theorem exists_frameAct_eq_add_pullGlobal {G T : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [IsCommMonObj G] [IsAlgClosed k] [IsAbelianVariety G] (F : InvariantFrame G)
    {L : (G ⊗ T).left.Modules} (hL : L.IsInvertible)
    (C C₂ : ConnectionAlong (fst G T) (snd G T) L) :
    ∃ θ : Fin F.rank → Γ(T.left, ⊤), ∀ i W (s : Γ(L, W)),
      F.frameAct C₂ i W s = F.frameAct C i W s + pullGlobal W (θ i) • s := by
  let a : FrameDerivative F L := ⟨F.frameAct C, F.isDerivativeAlong_frameAct C, F.frameAct_comm C⟩
  let a₂ : FrameDerivative F L :=
    ⟨F.frameAct C₂, F.isDerivativeAlong_frameAct C₂, F.frameAct_comm C₂⟩
  obtain ⟨θ, hθ⟩ := (FrameDerivative.bijective_translate hL a).2 a₂
  exact ⟨θ, fun i W s => (congrArg (fun b : FrameDerivative F L => b.op i W s) hθ).symm⟩

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ G)
  {T : Over (Spec (CommRingCat.of k))} {L : (G ⊗ T).left.Modules} {N : (X ⊗ T).left.Modules}
  (φ : L ⟶ (Scheme.Modules.pushforward (f ▷ T).left).obj N)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The pullback of a connection changed by a tuple changes by the combination of the coefficients
with that tuple, on pulled back sections. -/
theorem sum_frameCoeff_add_pullGlobal {C C₂ : ConnectionAlong (fst G T) (snd G T) L}
    (θ : Fin n → Γ(T.left, ⊤))
    (hθ : ∀ (i : Fin n) W (s : Γ(L, W)), (cotangentFrame b j₀ h₀).frameAct C₂ i W s =
      (cotangentFrame b j₀ h₀).frameAct C i W s + pullGlobal W (θ i) • s)
    {U : X.left.Opens} {W : (G ⊗ T).left.Opens} {V : (X ⊗ T).left.Opens}
    (hU : V ≤ (fst X T).left ⁻¹ᵁ U) (hW : V ≤ (f ▷ T).left ⁻¹ᵁ W) (P : vectorFields X U)
    (s : Γ(L, W)) :
    ∑ l : Fin n, pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) •
        N.res hW (pushApp (f ▷ T).left φ W ((cotangentFrame b j₀ h₀).frameAct C₂ l W s)) =
      ∑ l : Fin n, pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) •
          N.res hW (pushApp (f ▷ T).left φ W ((cotangentFrame b j₀ h₀).frameAct C l W s)) +
        (∑ l : Fin n, pullGlobal V (θ l) * pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l)) •
          N.res hW (pushApp (f ▷ T).left φ W s) := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hθ, map_add, res_add, smul_add, app_smul_pushforward, res_smul, smul_smul,
    mul_comm (pullGlobal V (θ l))]
  refine congrArg (fun c : Γ((X ⊗ T).left, V) =>
    pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) •
        N.res hW (pushApp (f ▷ T).left φ W ((cotangentFrame b j₀ h₀).frameAct C l W s)) +
      (pullSection (fst X T) hU (frameCoeff b j₀ h₀ f P l) * c) •
        N.res hW (pushApp (f ▷ T).left φ W s)) ?_
  exact (show _ = pullSection (f ▷ T) hW (pullGlobal W (θ l)) from rfl).trans
    (pullSection_comp (f ▷ T) (snd G T) (whiskerRight_snd f T) _ hW _ (θ l))

variable [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
  [IsAbelianVariety G] [IsCommMonObj G] [AlgebraicGeometry.IsIntegral G.left] [Smooth G.hom] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- **Connections on a family are those on its restriction to the curve**, when there is one. -/
theorem existsUnique_connection_of_isPullbackConnection (hL : L.IsInvertible)
    (hN : N.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction (f ▷ T).left).homEquiv L N).symm φ)]
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ))
    (C : ConnectionAlong (fst G T) (snd G T) L) (C' : ConnectionAlong (fst X T) (snd X T) N) :
    ∃! C₂ : ConnectionAlong (fst G T) (snd G T) L, IsPullbackConnection b j₀ h₀ f φ C₂ C' := by
  let F := cotangentFrame b j₀ h₀
  obtain ⟨C₁', hC₁, -⟩ := existsUnique_pullbackConnection b j₀ h₀ f φ hL C
  obtain ⟨ω, hω, hω'⟩ := exists_isFormAlong_act_eq hN C₁' C'
  obtain ⟨t, ht, htu⟩ := existsUnique_isFrameCombination (b := b) (j₀ := j₀) (h₀ := h₀) (f := f)
    hgen hω hdim
  obtain ⟨C₂, hC₂⟩ := exists_connection_add_pullGlobal F C t
  have hpull : IsPullbackConnection b j₀ h₀ f φ C₂ C' := fun {U W V} hU hW P s => by
    rw [sum_frameCoeff_add_pullGlobal b j₀ h₀ f φ t hC₂, hω', ← hC₁ hU hW P s]
    exact congrArg (fun c => _ + c • _) (ht U V hU (fun _ _ => trivial) P)
  refine ⟨C₂, hpull, fun C₃ h₃ => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_frameAct_eq_add_pullGlobal F hL C₂ C₃
  -- the combination with `θ` is zero
  have hzero : IsFrameCombination (T := T) b j₀ h₀ f (fun {U W} _ => 0) (R := ⊤) θ := by
    intro U V hU hR P
    refine (eq_zero_of_forall_smul_eq_zero hN fun V' l x => ?_).symm
    choose U₀ hxU e he using fun z => hL.exists_isGenerator (X := (G ⊗ T).left) z
    refine eq_of_res_eq_cover (fun z => (f ▷ T).left ⁻¹ᵁ U₀ z)
      (fun z => ⟨(f ▷ T).left z, hxU ((f ▷ T).left z)⟩) fun z V'' l' hz => ?_
    obtain ⟨r, hr⟩ := (isGenerator_app_of_adjoint_isIso (f ▷ T).left φ hL (he z) V'' hz).2
      (N.res l' x)
    have key : (∑ i : Fin n, pullGlobal V'' (θ i) *
        pullSection (fst X T) ((l'.trans l).trans hU) (frameCoeff b j₀ h₀ f P i)) •
          N.res hz (pushApp (f ▷ T).left φ (U₀ z) (e z)) = 0 := by
      have e₃ := h₃ ((l'.trans l).trans hU) hz P (e z)
      rw [sum_frameCoeff_add_pullGlobal b j₀ h₀ f φ θ hθ,
        ← hpull ((l'.trans l).trans hU) hz P (e z)] at e₃
      exact left_eq_add.1 e₃
    refine (res_smul l' _ x).trans (Eq.trans ?_ (map_zero _).symm)
    rw [← hr, smul_smul, mul_comm, ← smul_smul]
    refine (congrArg (r • ·) ((congrArg (· • _) ?_).trans key)).trans (smul_zero r)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_mul, _root_.map_mul, InvariantFrame.map_pullSection,
      InvariantFrame.map_pullSection, InvariantFrame.map_pullSection,
      InvariantFrame.map_pullSection]
  have hθ0 : θ = fun _ => 0 :=
    (existsUnique_isFrameCombination (b := b) (j₀ := j₀) (h₀ := h₀) (f := f) hgen
      (ω := fun {U W} _ => 0) ⟨fun _ _ _ => map_zero _, fun _ _ _ => rfl, fun _ _ _ =>
        (mul_zero _).symm⟩
      hdim).unique hzero fun U W h hR P => by
        simp only [map_zero, zero_mul, Finset.sum_const_zero]
        rfl
  refine F.eq_of_frameAct_eq fun i => funext fun W => AddMonoidHom.ext fun s => ?_
  exact (hθ i W s).trans (by rw [congrFun hθ0 i, map_zero, zero_smul, add_zero])

end SatakeTheory.RankOne.ClassicalLanglands

end
