import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.PointBundles
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackTorsor

/-!
# Connections on a family from connections on the curve

Let `M` on `G × B` have connections along `G` locally on `B`, and let `y` be a point of `B` with
values in `T`. Every connection along `X` on the pullback of `M` to `X × T` is the pullback of
exactly one connection on its pullback to `G × T`.

## Main results

* `ClassicalLanglands.exists_isPullbackDerivative_connection`: connections pull back along maps of
  points.
* `ClassicalLanglands.existsUnique_connection_curveBundle`: the correspondence.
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

variable {k : Type u} [Field k] {G B X T T' : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsCommMonObj G] {M : (G ⊗ B).left.Modules} {y : T ⟶ B} {y' : T' ⟶ B}

/-- A connection pulls back along a map of points. -/
theorem exists_isPullbackDerivative_connection (F : InvariantFrame G) (hM : M.IsInvertible)
    {g : T' ⟶ T} (hg : g ≫ y = y')
    (C : ConnectionAlong (fst G T) (snd G T) ((Scheme.Modules.pullback (G ◁ y).left).obj M)) :
    ∃ D : ConnectionAlong (fst G T') (snd G T') ((Scheme.Modules.pullback (G ◁ y').left).obj M),
      IsPullbackDerivative g hg (FrameDerivative.ofConnection (F := F) C)
        (FrameDerivative.ofConnection D) := by
  obtain ⟨a', ha', -⟩ := FrameDerivative.exists_isPullbackDerivative hM g hg
    (FrameDerivative.ofConnection (F := F) C)
  obtain ⟨D, hD, -⟩ := F.existsUnique_connection a'.op a'.isDerivativeAlong a'.comm
  refine ⟨D, ?_⟩
  rwa [show FrameDerivative.ofConnection (F := F) D = a' from FrameDerivative.ext (funext hD)]

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ G)
  [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  [IsAbelianVariety G] [AlgebraicGeometry.IsIntegral G.left] [Smooth G.hom] {m : ℕ}
  (hgen : ∀ a : 𝟙_ _ ⟶ G, ∃ z : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ z i ≫ f).prod = a)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
include hgen in
/-- **Connections on the curve come from exactly one connection on the group**, where these exist
locally on the base. -/
theorem existsUnique_connection_curveBundle (hM : M.IsInvertible)
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim G.left = (genus k X.left.functionField : ℕ))
    (hloc : ∀ z : B.left, ∃ W : B.left.Opens, z ∈ W ∧
      ∀ {U : Over (Spec (CommRingCat.of k))} (j : U ⟶ B), (∀ u, j.left u ∈ W) →
        Nonempty (ConnectionAlong (fst G U) (snd G U)
          ((Scheme.Modules.pullback (G ◁ j).left).obj M)))
    (C' : ConnectionAlong (fst X T) (snd X T) (curveBundle f M y)) :
    ∃! C : ConnectionAlong (fst G T) (snd G T) ((Scheme.Modules.pullback (G ◁ y).left).obj M),
      IsPullbackConnection b j₀ h₀ f (curveHom f M y) C C' := by
  let F := cotangentFrame b j₀ h₀
  choose W hzW hW using hloc
  let R : T.left → T.left.Opens := fun z => y.left ⁻¹ᵁ W (y.left z)
  let j : ∀ z, openOver (R z) ⟶ T := fun z => openι (R z)
  have : ∀ z, IsOpenImmersion (j z).left := fun z => inferInstanceAs (IsOpenImmersion (R z).ι)
  have hcov : ⨆ z, (j z).left.opensRange = ⊤ := eq_top_iff.2 fun z _ =>
    Opens.mem_iSup.2 ⟨z, (Scheme.Opens.opensRange_ι (R z)).symm ▸ hzW (y.left z)⟩
  -- the connection on each member of the cover
  have hD' : ∀ z, ∃! D' : ConnectionAlong (fst X (openOver (R z))) (snd X (openOver (R z)))
      (curveBundle f M (j z ≫ y)),
      IsHorizontal C' D' (X ◁ j z) (whiskerLeft_fst X (j z)) (curveTransition f M rfl) :=
    fun z => existsUnique_baseChangeConnection (j z) _ (hM.pullback _) C'
  choose D' hD' _ using hD'
  have hD : ∀ z, ∃ D, IsPullbackConnection b j₀ h₀ f (curveHom f M (j z ≫ y)) D (D' z) := fun z =>
    by
    obtain ⟨D₀⟩ := hW (y.left z) (j z ≫ y) fun u => u.2
    exact (existsUnique_connection_of_isPullbackConnection b j₀ h₀ f _ hgen (hM.pullback _)
      (hM.pullback _) hdim D₀ (D' z)).exists
  choose D hD using hD
  have hcomp : ∀ l l', ∃ (S : Over (Spec (CommRingCat.of k))) (w : S ⟶ B)
      (p : S ⟶ openOver (R l)) (q : S ⟶ openOver (R l')) (hp : p ≫ j l ≫ y = w)
      (hq : q ≫ j l' ≫ y = w)
      (c : FrameDerivative F ((Scheme.Modules.pullback (G ◁ w).left).obj M)),
      IsOpenImmersion p.left ∧ p ≫ j l = q ≫ j l' ∧
      Set.range (j l).left ∩ Set.range (j l').left ⊆ Set.range (p.left ≫ (j l).left) ∧
      IsPullbackDerivative p hp (FrameDerivative.ofConnection (D l)) c ∧
        IsPullbackDerivative q hq (FrameDerivative.ofConnection (D l')) c := fun l l' => by
    let r : openOver (R l ⊓ R l') ⟶ T := openι (R l ⊓ R l')
    obtain ⟨p, hp, -⟩ := openOver_lift (R l) r (by
      change Set.range (R l ⊓ R l').ι ⊆ _
      rw [Scheme.Opens.range_ι]
      exact Set.inter_subset_left)
    obtain ⟨q, hq, -⟩ := openOver_lift (R l') r (by
      change Set.range (R l ⊓ R l').ι ⊆ _
      rw [Scheme.Opens.range_ι]
      exact Set.inter_subset_right)
    have hp' : p ≫ j l ≫ y = r ≫ y := by rw [← Category.assoc, hp]
    have hq' : q ≫ j l' ≫ y = r ≫ y := by rw [← Category.assoc, hq]
    obtain ⟨E, hE⟩ := exists_isPullbackDerivative_connection F hM hp' (D l)
    obtain ⟨E₂, hE₂⟩ := exists_isPullbackDerivative_connection F hM hq' (D l')
    -- both pullbacks restrict to `C'` on the curve
    have key : ∀ (z : T.left) (i : openOver (R l ⊓ R l') ⟶ openOver (R z)) (hi : i ≫ j z = r)
        (hi' : i ≫ j z ≫ y = r ≫ y) (K : ConnectionAlong (fst G _) (snd G _)
          ((Scheme.Modules.pullback (G ◁ (r ≫ y)).left).obj M)),
        IsPullbackDerivative i hi' (FrameDerivative.ofConnection (F := F) (D z))
            (FrameDerivative.ofConnection K) →
          ∃ K', IsPullbackConnection b j₀ h₀ f (curveHom f M (r ≫ y)) K K' ∧
            IsHorizontal C' K' (X ◁ r) (whiskerLeft_fst X r) (curveTransition f M rfl) :=
      fun z i hi hi' K hK => by
      obtain ⟨K', hK', -⟩ :=
        existsUnique_pullbackConnection b j₀ h₀ f (curveHom f M (r ≫ y)) (hM.pullback _) K
      refine ⟨K', hK', ?_⟩
      have h := isHorizontal_curveTransition_comp hM rfl hi'
        (show (i ≫ j z) ≫ y = r ≫ y by rw [hi]) (hD' z)
        (isHorizontal_curveBundle hM hi' (hD z) hK' hK)
      have hr : ∀ (r' : openOver (R l ⊓ R l') ⟶ T) (he : r' = r) (h₁ : r' ≫ y = r ≫ y),
          IsHorizontal C' K' (X ◁ r') (whiskerLeft_fst X r') (curveTransition f M h₁) →
            IsHorizontal C' K' (X ◁ r) (whiskerLeft_fst X r) (curveTransition f M rfl) := by
        rintro r' rfl h₁ h
        exact h
      exact hr _ hi _ h
    obtain ⟨E', hEE', hE'⟩ := key l p hp hp' E hE
    obtain ⟨E₂', hE₂E₂', hE₂'⟩ := key l' q hq hq' E₂ hE₂
    obtain rfl : E' = E₂' := eq_of_isHorizontal_baseChange r _ (hM.pullback _) hE' hE₂'
    obtain rfl : E = E₂ := (existsUnique_connection_of_isPullbackConnection b j₀ h₀ f _ hgen
      (hM.pullback _) (hM.pullback _) hdim E E').unique hEE' hE₂E₂'
    have hpo : IsOpenImmersion (p ≫ openι (R l)).left := by
      rw [hp]
      exact inferInstanceAs (IsOpenImmersion (R l ⊓ R l').ι)
    have hpo' : IsOpenImmersion (p.left ≫ (R l).ι) := hpo
    refine ⟨_, r ≫ y, p, q, hp', hq', FrameDerivative.ofConnection E,
      IsOpenImmersion.of_comp p.left (R l).ι, hp.trans hq.symm, ?_, hE, hE₂⟩
    rw [← Over.comp_left, hp]
    change Set.range (R l).ι ∩ Set.range (R l').ι ⊆ Set.range (R l ⊓ R l').ι
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact subset_rfl
  obtain ⟨a₀, ha₀⟩ := FrameDerivative.exists_glue hM j (fun z => rfl) hcov
    (fun z => FrameDerivative.ofConnection (D z)) hcomp
  obtain ⟨C, hC, -⟩ := F.existsUnique_connection a₀.op a₀.isDerivativeAlong a₀.comm
  have hCa : FrameDerivative.ofConnection (F := F) C = a₀ := FrameDerivative.ext (funext hC)
  obtain ⟨C'', hC'', -⟩ :=
    existsUnique_pullbackConnection b j₀ h₀ f (curveHom f M y) (hM.pullback _) C
  have hC''' : ∀ z,
      IsHorizontal C'' (D' z) (X ◁ j z) (whiskerLeft_fst X (j z)) (curveTransition f M rfl) :=
    fun z => isHorizontal_curveBundle hM rfl hC'' (hD z) (by rw [hCa]; exact ha₀ z)
  obtain rfl : C'' = C' := eq_of_isHorizontal_cover j hcov (hM.pullback _)
    (fun z => curveTransition f M (rfl : j z ≫ y = _)) hC''' hD'
  exact existsUnique_connection_of_isPullbackConnection b j₀ h₀ f _ hgen (hM.pullback _)
    (hM.pullback _) hdim C C''

end SatakeTheory.RankOne.ClassicalLanglands

end
