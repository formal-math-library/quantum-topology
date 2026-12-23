import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveAdjoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReducedChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelPoles

/-!
# Poles of induced chains

A chain of modifications for a group `M` gives one for a group `G` along a homomorphism `M → G`. If
the first bundle of the induced chain has small poles in a representation of `G`, as a modification
of the last one, then so has that of the given chain in the restriction of the representation.

## Main results

* `MainEquivalence.HasPolesLE.of_inducedGlobalBundles`: modifications in a chain.
* `MainEquivalence.HasPolesLE.of_inducedSlice`: chains over a part.
* `MainEquivalence.HasKernelPoles.pullback_inducedFibre`: classes of crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke ModuleOperation
  SatakeTheory.Tori SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)

namespace MainEquivalence

/-- Maps over a pullback square that agree on the two sides. -/
theorem comp_eq_comp_of_isPullback {C : Type*} [Category* C] {Z P Q M M' B B' W W' D E F : C}
    {p : Z ⟶ P} {q : Z ⟶ Q} {l : P ⟶ M} {l' : Q ⟶ M'} {t : M ⟶ B} {t' : M' ⟶ B'} {s : M ⟶ W}
    {s' : M' ⟶ W'} {r : M ⟶ M'} {b : B ⟶ B'} {w : W ⟶ W'} {m : M ⟶ D} {m' : M' ⟶ D}
    {x : P ⟶ B} {x' : Q ⟶ B'} {y : P ⟶ E} {y' : Q ⟶ E} {a : E ⟶ D} {u : B' ⟶ F} {v : D ⟶ F}
    (h : IsPullback t' m' u v) (hl : l ≫ t = x) (hl' : l' ≫ t' = x') (hm : l ≫ m = y ≫ a)
    (hm' : l' ≫ m' = y' ≫ a) (hx : q ≫ x' = p ≫ x ≫ b) (hy : q ≫ y' = p ≫ y)
    (ht : r ≫ t' = t ≫ b) (hr : r ≫ m' = m) (hs : r ≫ s' = s ≫ w) :
    q ≫ l' ≫ s' = p ≫ (l ≫ s) ≫ w := by
  have key : q ≫ l' = p ≫ l ≫ r := h.hom_ext
    (by rw [Category.assoc, hl', hx, Category.assoc, Category.assoc, ht, reassoc_of% hl])
    (by rw [Category.assoc, hm', reassoc_of% hy, Category.assoc, Category.assoc, hr, hm])
  rw [reassoc_of% key, hs, Category.assoc]

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Bottom

variable {I : Type u} [Fintype I] {V W U : GlobalChain.{u, u + 1} X (hopfGroup k H₁)}
  (T : InducedGlobalBundles φ V) (S : InducedGlobalBundles φ W) (R : InducedGlobalBundles φ U)
  {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U} [IsIso f.map] {d : GlobalCut W.operation}
  {c : GlobalCut V.operation} {N : GlobalNode U.operation} {h₁ : c.1 ≤ N.lift g.operation}
  {h₂ : d.1 ≤ N.lift f.operation} {ψ : V.algebra ⟶ W.algebra} {hψ : ψ ≫ f.map = g.map}
  {x : I → (testScheme V.algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x ψ.hom j}

/-- **The poles of a modification in a chain** in the restriction of a representation are at most
those of the induced modification. -/
theorem HasPolesLE.of_inducedGlobalBundles [IsIso (S.map R f).map] {n : ℕ}
    {C : Fin n → Fin n → H₂} (hC : FDComod.IsComatrix (k := k) C) {a : I → ℤ}
    (h : HasPolesLE a C (bottomModification (V := T.chain) (W := S.chain) (U := R.chain)
      (S.map R f) (T.map R g) d c N h₁ h₂ ψ hψ x hN).off) :
    HasPolesLE a (fun p q ↦ φ (C p q)) (bottomModification f g d c N h₁ h₂ ψ hψ x hN).off := by
  refine h.of_torsorMapAlong (T.cutAlong c) (S.cutAlong d) (fun {Z p q} h h' ↦ ?_) hC
  exact comp_eq_comp_of_isPullback (sourceMap (T.map R g) c N h₁).isPullback
    (MapOver.lift_hom_fst _ _ _ _) (MapOver.lift_hom_fst _ _ _ _)
    (MapOver.isPullback _).w (MapOver.isPullback _).w h h' (along_sourceMap T R g c N h₁)
    (R.along N).hom_proj (along_sourceMap S R f d N h₂)

end Bottom

variable [Algebra.FiniteType k H₂] {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} {N : GlobalNode σ}
  {v : (curveFibre X (hopfGroup k H₁) σ).obj}

variable (φ) in
/-- The induced chain, over the induced part. -/
def inducedSlice (y : (sliceTotal (curveTransport X (hopfGroup k H₁) o) v).obj) :
    (sliceTotal (curveTransport X (hopfGroup k H₂) o) ((plainCurveAlong φ X σ).obj v)).obj :=
  ⟨(plainCurveAlong φ X ρ).obj y.1, (plainCurveAlong φ X σ).map y.2 ≫
    (fibreTransportApp (globalChainFunctor φ X) (𝟭 _) rfl curveBase_exists_lift
      curveBase_exists_lift curveBase_existsUnique_factor o y.1).hom⟩

/-- **The poles of a chain over a part** in the restriction of a representation are at most those
of the induced chain. -/
theorem HasPolesLE.of_inducedSlice (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
    {y : (sliceTotal (curveTransport X (hopfGroup k H₁) o) v).obj} {m : ℕ} {c : Fin m → Fin m → H₂}
    (hc : FDComod.IsComatrix (k := k) c) {p : Fin σ.tgt.size → ℤ}
    (h : HasPolesLE (fun t ↦ p (stepLabel N _ t)) c
      (stepModification hN hN' (inducedSlice φ y)).off) :
    HasPolesLE (fun t ↦ p (stepLabel N v t)) (fun a b ↦ φ (c a b))
      (stepModification hN hN' y).off := by
  let F := globalChainFunctor φ X
  let θ := fibreTransportApp F (𝟭 _) rfl curveBase_exists_lift curveBase_exists_lift
    curveBase_existsUnique_factor o y.1
  have hθ := (fibreTransportApp_spec F (𝟭 _) rfl curveBase_exists_lift curveBase_exists_lift
    curveBase_existsUnique_factor o y.1).2
  have hθ' : θ.hom.1 ≫ θ.inv.1 = 𝟙 _ := congrArg Subtype.val θ.hom_inv_id
  let S := inducedGlobal φ (stepChain y).1
  let R := inducedGlobal φ ((curveTransport X (hopfGroup k H₁) o).obj (stepChain y)).1
  let T := inducedGlobal φ v.1
  have hs : IsIso (S.map R (stepSource y)).map := isIso_stepSource_map y
  have hp := isPush_stepModification_of_hom (W := S.chain) (U := R.chain) hN hN'
    (inducedSlice φ y) (GlobalChain.Hom.id S.chain) θ.inv.1 (S.map R (stepSource y))
    (d := cutAt (stepChain y) (GlobalCut.start ρ))
    (M := nodeAt ((curveTransport X (hopfGroup k H₁) o).obj (stepChain y)) N)
    (g := T.map R (stepTarget y).1) (stepStart_le hN y) (wholeStart_le hN' y)
    (stepParam y) (stepParam_comp y) (stepPoints_mem y) (GlobalNode.lift_id _).ge
    (nodeAt_lift θ.inv N).le
    ((Category.id_comp (S.map R (stepSource y) : S.chain ⟶ R.chain)).trans
      ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hθ'.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.inv.1) hθ)))))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ').trans (Category.comp_id _)))
  exact HasPolesLE.of_inducedGlobalBundles T S R hc (h.of_isPush hc hp)

variable [CharZero k] {L L' : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (L'.tensor L')) (L₂.pullback (bunHopfMap X φ))) {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {f : SheafClasses (labelsActionFibre L₂ e).deRham} {p : Fin s → ℤ}

/-- **Classes on induced chains**: bounds for the poles of the chains where a class lives restrict
to the chains whose induced chains are such. -/
theorem HasKernelPoles.pullback_inducedFibre {m : ℕ} {c : Fin m → Fin m → H₂}
    (hc : FDComod.IsComatrix (k := k) c) (h : HasKernelPoles p c f) :
    HasKernelPoles p (fun a b ↦ φ (c a b))
      (pullbackClass (deRhamMap (inducedFibre i (mapOperation (colourAction.{u + 1} n e)))) f) := by
  intro Y hY hf v y hy
  have hY' : IsField ((labelsActionFibre L₂ e).p.obj ((inducedFibre i _).obj Y)) :=
    ((inducedFibre i (mapOperation (colourAction.{u + 1} n e))).w_obj Y).symm ▸ hY
  exact HasPolesLE.of_inducedSlice rfl (isLeastOverStart_reachedNode _).start_le hc
    (h hY' (mt (vanishesAt_pullbackClass_iff _).2 hf)
      (congrArg (plainCurveAlong φ X _).obj hy))

end MainEquivalence
