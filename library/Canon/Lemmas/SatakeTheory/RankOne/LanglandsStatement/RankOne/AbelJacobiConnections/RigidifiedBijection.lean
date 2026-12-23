import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.ConnectionIso
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.DegreeZero
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.ModuliPoints

/-!
# Rigidified line bundles with connection on the curve are points of the moduli

If every line bundle of degree zero on the fibres of `X × T`, trivial along a point, is the
pullback of `M` at exactly one point of `B`, and `V` represents the connections on the pullbacks
of `M` to the group, then such a bundle with a connection along `X` is the pullback of the
universal one by exactly one map `T ⟶ V`.

## Main results

* `ClassicalLanglands.existsUnique_map_of_connection`: universality on the curve.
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

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Horizontality is unchanged by an isomorphism of the target carrying one connection to the
other. -/
theorem isHorizontal_comp_iso_iff {k : Type u} [Field k]
    {X T T' : Over (Spec (CommRingCat.of k))} {g : X ⊗ T' ⟶ X ⊗ T}
    {hg : g ≫ fst X T = fst X T'}
    {N₀ : (X ⊗ T).left.Modules} {N N' : (X ⊗ T').left.Modules}
    {φ : N₀ ⟶ (Scheme.Modules.pushforward g.left).obj N'} (ψ : N' ≅ N)
    {C₀ : ConnectionAlong (fst X T) (snd X T) N₀}
    {C' : ConnectionAlong (fst X T') (snd X T') N'}
    {C : ConnectionAlong (fst X T') (snd X T') N}
    (h : ∀ (U : X.left.Opens) (V : (X ⊗ T').left.Opens)
      (h : V ≤ (fst X T').left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N', V)),
      (ψ.hom.app V).hom (C'.act h P s) = C.act h P ((ψ.hom.app V).hom s)) :
    IsHorizontal C₀ C' g hg φ ↔
      IsHorizontal C₀ C g hg (φ ≫ (Scheme.Modules.pushforward g.left).map ψ.hom) := by
  refine and_congr_right fun _ => ⟨fun hh U W hW P s =>
    (congrArg (ψ.hom.app _).hom (hh U W hW P s)).trans (h U _ _ P _), fun hh U W hW P s => ?_⟩
  have hinv : ∀ (O : (X ⊗ T').left.Opens) (w : Γ(N', O)),
      (ψ.inv.app O).hom ((ψ.hom.app O).hom w) = w := fun O w =>
    congrArg (fun q => (Scheme.Modules.Hom.app q O).hom w) ψ.hom_inv_id
  exact (hinv _ _).symm.trans ((congrArg (ψ.inv.app _).hom
    ((hh U W hW P s).trans (h U _ _ P _).symm)).trans (hinv _ _))

variable {k : Type u} [Field k] {G B X T : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsCommMonObj G] {M : (G ⊗ B).left.Modules}
  {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G) [CharZero k] [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  [IsAbelianVariety G] [AlgebraicGeometry.IsIntegral G.left] [Smooth G.hom] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ z : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ z i ≫ f).prod = a)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- **A rigidified line bundle with connection on the curve is the pullback of the universal one
by exactly one map to the moduli.** -/
theorem existsUnique_map_of_connection (hM : M.IsInvertible) {V : Over B.left}
    (e : (connectionFunctor (cotangentFrame b j₀ h₀) hM).RepresentableBy V)
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ))
    (hloc : ∀ z : B.left, ∃ W : B.left.Opens, z ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        Nonempty (ConnectionAlong (fst G U) (snd G U)
          ((Scheme.Modules.pullback (G ◁ j).left).obj M)))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (hpt : ∀ {N : (X ⊗ T).left.Modules}, N.IsInvertible →
      Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
        SheafOfModules.unit T.left.ringCatSheaf) → HasFibreDegree N 0 →
      ∃! y : T ⟶ B, Nonempty (curveBundle f M y ≅ N))
    (hfun : Function.Surjective ((snd X T).left.app ⊤))
    {C₀ : ConnectionAlong (fst G _) (snd G _)
      ((Scheme.Modules.pullback (G ◁ point V).left).obj M)}
    {C₀' : ConnectionAlong (fst X _) (snd X _) (curveBundle f M (point V))}
    (hC₀ : FrameDerivative.ofConnection C₀ = e.homEquiv (𝟙 V))
    (hC₀' : IsPullbackConnection b j₀ h₀ f (curveHom f M (point V)) C₀ C₀')
    {N : (X ⊗ T).left.Modules} (hN : N.IsInvertible)
    (hx : Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj N ≅
      SheafOfModules.unit T.left.ringCatSheaf))
    (C : ConnectionAlong (fst X T) (snd X T) N) :
    ∃! g : T ⟶ (Over.map B.hom).obj V,
      ∃ χ : curveBundle f M (point V) ⟶ (Scheme.Modules.pushforward (X ◁ g).left).obj N,
        IsIso (((pullbackPushforwardAdjunction (X ◁ g).left).homEquiv _ _).symm χ) ∧
          IsHorizontal C₀' C (X ◁ g) (whiskerLeft_fst X g) χ := by
  have hpty := hpt hN hx (hasFibreDegree_zero_of_connection hN C)
  obtain ⟨y, ⟨ψ⟩, -⟩ := hpty
  obtain ⟨C', hC'⟩ := exists_connectionAlong_of_iso ψ C
  obtain ⟨g, ⟨hg, hhor⟩, huniq⟩ :=
    existsUnique_point_of_connection b j₀ h₀ f hM e hgen hdim hloc hC₀ hC₀' C'
  refine ⟨g, ⟨curveTransition f M hg ≫ (Scheme.Modules.pushforward (X ◁ g).left).map ψ.hom,
    ?_, (isHorizontal_comp_iso_iff ψ hC').1 hhor⟩, fun g' ⟨χ, hχ, hhor'⟩ => ?_⟩
  · rw [Adjunction.homEquiv_naturality_right_symm]
    infer_instance
  · have key : ∀ (y' : T ⟶ B) (hg' : g' ≫ point V = y'),
        ∃ ψ' : curveBundle f M y' ≅ N,
          curveTransition f M hg' ≫ (Scheme.Modules.pushforward (X ◁ g').left).map ψ'.hom = χ := by
      intro y' hg'
      let a := ((pullbackPushforwardAdjunction (X ◁ g').left).homEquiv _ _).symm χ
      let t := ((pullbackPushforwardAdjunction (X ◁ g').left).homEquiv _ _).symm
        (curveTransition f M hg')
      have : IsIso a := hχ
      refine ⟨(asIso t).symm ≪≫ asIso a, ?_⟩
      apply ((pullbackPushforwardAdjunction (X ◁ g').left).homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_naturality_right_symm, Iso.trans_hom, Iso.symm_hom, asIso_inv,
        asIso_hom]
      exact IsIso.hom_inv_id_assoc t a
    obtain ⟨ψ₁, -⟩ := key _ rfl
    have hy : g' ≫ point V = y :=
      (hpt hN hx (hasFibreDegree_zero_of_connection hN C)).unique ⟨ψ₁⟩ ⟨ψ⟩
    obtain ⟨ψ', hψ'⟩ := key y hy
    obtain ⟨C₁, hC₁⟩ := exists_connectionAlong_of_iso ψ' C
    obtain rfl : C₁ = C' := connectionAlong_eq_of_iso hfun (hM.pullback _) hC₁ hC'
    rw [← hψ'] at hhor'
    exact huniq g' ⟨hy, (isHorizontal_comp_iso_iff ψ' hC₁).2 hhor'⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
