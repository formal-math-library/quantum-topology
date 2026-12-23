import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartRoots
import Canon.Lemmas.MainEquivalence.Kernels.ChainParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepTransport

/-!
# Morphisms of chains with roots from those of two parts

Let two parts of an operation have together all its cuts, and one cut in common.  A morphism between
two chains with roots over the operation is the same as morphisms between their transports to the
parts that agree at the common cut.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_of_parts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {ρ σ τ : ModuleOperation.{u + 1}}

omit [IsSmoothProjectiveCurve X.hom] in
/-- A map of roots factors through an isomorphism of roots if the map of bundles does. -/
theorem exists_root_comp_eq {L : StackLine (bunStack X (hopfGroup k H))} {S T U : SquareRootPoint L}
    (x : S ⟶ T) (w : U ⟶ T) (hw : IsIso w) {a : S.point ⟶ U.point} (h : x.point = a ≫ w.point) :
    ∃ y : S ⟶ U, y.point = a ∧ x = y ≫ w :=
  ⟨x ≫ inv w, LanglandsTheory.SegalSquare.comp_inv_point x w h, by simp⟩

/-- Identifications on both sides of a morphism. -/
private theorem eqToHom_comp_conj {C : Type*} [Category* C] {a b r s a' b' : C} (f : r ⟶ s)
    (e₁ : a = b) (e₂ : b = r) (e₃ : s = b') (e₄ : a = r) (e₅ : s = a') (e₆ : a' = b') :
    eqToHom e₁ ≫ eqToHom e₂ ≫ f ≫ eqToHom e₃ =
      (eqToHom e₄ ≫ f ≫ eqToHom e₅) ≫ eqToHom e₆ := by
  subst e₁ e₂ e₅
  simp

section Part

variable {o : ρ ⟶ σ} {a b : (rootedCurveFibre L ρ).obj}

/-- A chain and its transport are over isomorphic algebras. -/
instance isIso_map_toTransport : IsIso (GlobalChain.Hom.map (toTransport L o a).chain) :=
  (congrArg (fun f => IsIso f) (map_algebra_transportHom L o a)).mpr
    (eqToIso (transportObj_snd (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a)).isIso_hom

/-- The root of a chain is that of its transport. -/
instance isIso_rootAlong {D : GlobalCut ρ} {c : GlobalCut σ} (hD : D = c.lift o) :
    IsIso (rootAlong L hD a) :=
  LanglandsTheory.SegalSquare.isIso_of_isIso_algebra _
    ((congrArg (fun f => IsIso f) (congrArg BunPoint.Hom.map
      (RootedGlobalChain.Hom.root_point (toTransport L o a) (cutAt_toTransport L hD a)))).mpr
        (isIso_map_toTransport L))

variable {D : GlobalCut ρ} {c : GlobalCut σ} (hD : D = c.lift o)
  (m : (rootedCurveTransport L o).obj a ⟶ (rootedCurveTransport L o).obj b)

/-- A morphism of transports, from the chain. -/
abbrev fromChain : a.1.chain ⟶ ((rootedCurveTransport L o).obj b).1.chain :=
  GlobalChain.Hom.comp (toTransport L o a).chain (RootedGlobalChain.Hom.chain m.1)

include hD in
/-- The cut of a chain over the lift of one of a part. -/
theorem cutAt_le_lift_fromChain : (cutAt ((forgetCurveRoots L ρ).obj a) D).1 ≤
    (cutAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L o).obj b)) c).1.lift
      (GlobalChain.Hom.operation (fromChain L m)) :=
  (congrArg Subtype.val (cutAt_toTransport L hD a)).le.trans
    ((GlobalNode.lift_monotone (toTransport L o a).chain.operation
      (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L σ).map m) c)).le).trans
        (GlobalNode.lift_comp _ _ _).ge)

/-- The map of bundles under one of roots. -/
theorem point_rootAlong_comp :
    SquareRootPoint.Hom.point (rootAlong L hD a ≫ (rootFunctor L c).map m) =
      GlobalChain.cutMap (fromChain L m) (cutAt_le_lift_fromChain L hD m) := by
  refine (SquareRootPoint.comp_point _ _).trans ((congrArg₂ (· ≫ ·)
    (RootedGlobalChain.Hom.root_point (toTransport L o a) (cutAt_toTransport L hD a))
    (rootHom_point m c)).trans ?_)
  exact (GlobalChain.cutMap_comp (toTransport L o a).chain (RootedGlobalChain.Hom.chain m.1)
    (cutAt_le_lift_fromChain L hD m) (congrArg Subtype.val (cutAt_toTransport L hD a)).le
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L σ).map m) c)).le).symm

variable {m}

/-- A map of roots that goes to one of a part gives one of bundles. -/
theorem point_comp_rootAlong {r : (rootFunctor L D).obj a ⟶ (rootFunctor L D).obj b}
    (h : rootAlong L hD a ≫ (rootFunctor L c).map m = r ≫ rootAlong L hD b) :
    SquareRootPoint.Hom.point r ≫ GlobalChain.cutMap (toTransport L o b).chain
        (congrArg Subtype.val (cutAt_toTransport L hD b)).le =
      GlobalChain.cutMap (fromChain L m) (cutAt_le_lift_fromChain L hD m) := by
  refine Eq.trans ?_ (((congrArg SquareRootPoint.Hom.point h).symm).trans
    (point_rootAlong_comp L hD m))
  exact (congrArg (_ ≫ ·) (RootedGlobalChain.Hom.root_point (toTransport L o b)
    (cutAt_toTransport L hD b)).symm).trans (SquareRootPoint.comp_point _ _).symm

/-- A morphism of chains that goes to one of their parts has the maps of roots of the parts. -/
theorem exists_rootAlong_comp {φ : (forgetCurveRoots L ρ).obj a ⟶ (forgetCurveRoots L ρ).obj b}
    (h : φ.1 ≫ (toTransport L o b).chain = fromChain L m) :
    ∃ w : (rootFunctor L D).obj a ⟶ (rootFunctor L D).obj b,
      SquareRootPoint.Hom.point w = (cutFunctor D).map φ ∧
        rootAlong L hD a ≫ (rootFunctor L c).map m = w ≫ rootAlong L hD b := by
  refine exists_root_comp_eq (rootAlong L hD a ≫ (rootFunctor L c).map m) (rootAlong L hD b)
    (isIso_rootAlong L hD) ?_
  have h₁ := (congrArg Subtype.val (cutAt_lift φ D)).le
  have h₂ := (congrArg Subtype.val (cutAt_toTransport L hD b)).le
  refine (point_rootAlong_comp L hD m).trans ((LanglandsTheory.SegalSquare.cutMap_congr_hom h.symm _
    (h₁.trans ((GlobalNode.lift_monotone (GlobalChain.Hom.operation φ.1) h₂).trans
      (GlobalNode.lift_comp _ _ _).ge))).trans ((GlobalChain.cutMap_comp φ.1
        (toTransport L o b).chain _ h₁ h₂).trans ?_))
  exact congrArg (_ ≫ ·)
    (RootedGlobalChain.Hom.root_point (toTransport L o b) (cutAt_toTransport L hD b)).symm

variable (m) in
/-- The operation of a morphism from a chain to the transport of another one. -/
theorem operation_fromChain :
    eqToHom (a.2.trans b.2.symm) ≫ GlobalChain.Hom.operation (toTransport L o b).chain =
      GlobalChain.Hom.operation (fromChain L m) := by
  have h (d : (rootedCurveFibre L ρ).obj) : (toTransport L o d).chain.operation =
      eqToHom d.2 ≫ o ≫ eqToHom ((rootedCurveTransport L o).obj d).2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o d)
  exact (congrArg (eqToHom _ ≫ ·) (h b)).trans ((eqToHom_comp_conj o _ _ _ _ _ _).trans
    (congrArg₂ (· ≫ ·) (h a) (hom_operation ((forgetCurveRoots L σ).map m))).symm)

/-- A part with all labels has all labels of a chain. -/
theorem surjective_labelMap_toTransport (hl : Function.Surjective (ModuleOperation.labelMap o)) :
    Function.Surjective (ModuleOperation.labelMap (toTransport L o b).chain.operation) := by
  have h {ν ν' : ModuleOperation.{u + 1}} (e : ν = ν') :
      Function.Surjective (ModuleOperation.labelMap (eqToHom e)) := by
    subst e
    exact fun i => ⟨i, rfl⟩
  intro i
  obtain ⟨i, rfl⟩ := h (operation_eq ((forgetCurveRoots L ρ).obj b)) i
  obtain ⟨j, rfl⟩ := hl i
  exact ⟨_, (labelAt_labelMap L o b j).symm⟩

variable [IsAlgClosed k]

/-- Morphisms of chains with roots over an operation are determined by the maps of roots. -/
theorem hom_ext_roots {φ ψ : a ⟶ b}
    (h : ∀ D, (rootFunctor L D).map φ = (rootFunctor L D).map ψ) : φ = ψ := by
  refine hom_ext_rootHom (Subtype.ext (chainHom_ext_cut
    ((hom_operation _).trans (hom_operation _).symm)
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L ρ).map φ) (GlobalCut.start ρ))).le
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L ρ).map ψ) (GlobalCut.start ρ))).le
    ((rootHom_point φ _).symm.trans ((congrArg SquareRootPoint.Hom.point (h _)).trans
      (rootHom_point ψ _))))) h

/-- A morphism of chains transports to one with the same maps of roots. -/
theorem rootedCurveTransport_map_eq {φ : a ⟶ b}
    {m : (rootedCurveTransport L o).obj a ⟶ (rootedCurveTransport L o).obj b}
    (h : ∀ c : GlobalCut σ, rootAlong L rfl a ≫ (rootFunctor L c).map m =
      (rootFunctor L (c.lift o)).map φ ≫ rootAlong L rfl b) :
    (rootedCurveTransport L o).map φ = m :=
  hom_ext_roots L fun c => (cancel_epi (rootAlong L rfl a)).1
    ((rootAlong_naturality L rfl φ).symm.trans (h c).symm)

end Part

variable [IsAlgClosed k] {o : ρ ⟶ σ} {o' : ρ ⟶ τ}

/-- **Morphisms of chains with roots from those of two parts** that have together all cuts, and one
in common, at which the morphisms agree. -/
theorem exists_hom_of_parts (hl : Function.Surjective (ModuleOperation.labelMap o))
    (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
    (hcut : ∀ D : GlobalCut ρ, (∃ c : GlobalCut σ, D = c.lift o) ∨ ∃ c : GlobalCut τ, D = c.lift o')
    {D : GlobalCut ρ} {c : GlobalCut σ} {c' : GlobalCut τ} (hD : D = c.lift o)
    (hD' : D = c'.lift o')
    (hcommon : ∀ (d : GlobalCut σ) (d' : GlobalCut τ), d.lift o = d'.lift o' → d = c)
    {a b : (rootedCurveFibre L ρ).obj}
    (m : (rootedCurveTransport L o).obj a ⟶ (rootedCurveTransport L o).obj b)
    (m' : (rootedCurveTransport L o').obj a ⟶ (rootedCurveTransport L o').obj b)
    (r : (rootFunctor L D).obj a ⟶ (rootFunctor L D).obj b)
    (h : rootAlong L hD a ≫ (rootFunctor L c).map m = r ≫ rootAlong L hD b)
    (h' : rootAlong L hD' a ≫ (rootFunctor L c').map m' = r ≫ rootAlong L hD' b) :
    ∃ φ : a ⟶ b, (rootedCurveTransport L o).map φ = m ∧ (rootedCurveTransport L o').map φ = m' := by
  obtain ⟨f, hf, hm, hm'⟩ := exists_chainHom_of_parts (u := fromChain L m)
    (u' := (toTransport L o b).chain) (v := fromChain L m') (v' := (toTransport L o' b).chain)
    (operation_fromChain L m) (operation_fromChain L m') (surjective_labelMap_toTransport L hl)
    (fun E => by
      obtain ⟨D, rfl⟩ := exists_cutAt_eq ((forgetCurveRoots L ρ).obj b) E
      exact (hcut D).imp (fun ⟨c, hc⟩ => ⟨_, cutAt_toTransport L hc b⟩)
        fun ⟨c, hc⟩ => ⟨_, cutAt_toTransport L hc b⟩)
    (c := cutAt ((forgetCurveRoots L ρ).obj b) D) (c' := cutAt ((forgetCurveRoots L ρ).obj a) D)
    ((congrArg (fun f => D.lift f) (eqToHom_trans _ _).symm).trans (lift_lift _ _ D).symm)
    (SquareRootPoint.Hom.point r) (congrArg Subtype.val (cutAt_toTransport L hD b)).le
    (cutAt_le_lift_fromChain L hD m) (point_comp_rootAlong L hD h)
    (congrArg Subtype.val (cutAt_toTransport L hD' b)).le (cutAt_le_lift_fromChain L hD' m')
    (point_comp_rootAlong L hD' h')
  let φ : (forgetCurveRoots L ρ).obj a ⟶ (forgetCurveRoots L ρ).obj b :=
    ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 (hf.trans
      ((eqToHom_trans a.2 b.2.symm).symm.trans
        (congrArg (eqToHom a.2 ≫ ·) (Category.id_comp (eqToHom b.2.symm)).symm)))⟩
  have key (E : GlobalCut ρ) : ∃ w : (rootFunctor L E).obj a ⟶ (rootFunctor L E).obj b,
      SquareRootPoint.Hom.point w = (cutFunctor E).map φ ∧
      (∀ (d : GlobalCut σ) (e : E = d.lift o),
        rootAlong L e a ≫ (rootFunctor L d).map m = w ≫ rootAlong L e b) ∧
      ∀ (d : GlobalCut τ) (e : E = d.lift o'),
        rootAlong L e a ≫ (rootFunctor L d).map m' = w ≫ rootAlong L e b := by
    by_cases hE : E = D
    · subst hE
      obtain ⟨w, hw, hw'⟩ := exists_rootAlong_comp L hD (φ := φ) hm
      obtain rfl : w = r := (cancel_mono (rootAlong L hD b)).1 (hw'.symm.trans h)
      refine ⟨w, hw, fun d e => ?_, fun d e => ?_⟩
      · obtain rfl := hi (hD.symm.trans e)
        exact h
      · obtain rfl := hi' (hD'.symm.trans e)
        exact h'
    · obtain ⟨d, e⟩ | ⟨d, e⟩ := hcut E
      · obtain ⟨w, hw, hw'⟩ := exists_rootAlong_comp L e (φ := φ) hm
        refine ⟨w, hw, fun d' e' => ?_, fun d' e' => (hE ?_).elim⟩
        · obtain rfl := hi (e.symm.trans e')
          exact hw'
        · exact e.trans ((congrArg _ (hcommon _ _ (e.symm.trans e'))).trans hD.symm)
      · obtain ⟨w, hw, hw'⟩ := exists_rootAlong_comp L e (φ := φ) hm'
        refine ⟨w, hw, fun d' e' => (hE ?_).elim, fun d' e' => ?_⟩
        · exact e'.trans ((congrArg _ (hcommon _ _ (e'.symm.trans e))).trans hD.symm)
        · obtain rfl := hi' (e.symm.trans e')
          exact hw'
  choose w hw hw₁ hw₂ using key
  obtain ⟨χ, -, hχ⟩ := exists_rootHom_eq φ w hw
  exact ⟨χ, rootedCurveTransport_map_eq L fun d => (hw₁ _ d rfl).trans
    (congrArg (· ≫ _) (hχ _).symm), rootedCurveTransport_map_eq L fun d => (hw₂ _ d rfl).trans
      (congrArg (· ≫ _) (hχ _).symm)⟩

end SatakeTheory.MainEquivalence

end
