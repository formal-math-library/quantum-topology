import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CanonicalRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscMaps
import Canon.Lemmas.MainEquivalence.Isogeny.CrossChains

/-!
# Roots on the discs of induced chains

A chain of `M`-bundles on the curve with roots restricts to the disc of its colour.  An isomorphism
from the canonical root there gives a map to the chain on the disc with its canonical root.  When
such maps give maps of the induced chains of `G`-bundles, these give isomorphisms from the canonical
root of the induced chain on the disc to the restriction of its roots.

## Main definitions and results

* `MainEquivalence.rootedCross`: the restriction to the disc with its canonical root.
* `MainEquivalence.existsUnique_discRoot`: the isomorphism for the induced chain, with
  `MainEquivalence.discRoot_naturality` and `MainEquivalence.discRoot_neg`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke SSet SatakeTheory SatakeTheory.Tori MainEquivalence.LeviTwist

namespace MainEquivalence

/-- The inverse of a map over an identity is over the identity. -/
theorem map_inv_of_map_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b : C}
    (r : a ⟶ b) [IsIso r] (h : F.obj a = F.obj b) (hr : F.map r = eqToHom h) :
    F.map (inv r) = eqToHom h.symm := by
  simp [hr]

section Signs

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))

/-- The sign of the first root gives that of the induced chain. -/
theorem inducedRoots_map_startNeg (A : RootedGlobalChain.{u, u + 1} L') :
    (inducedRoots i).map (startNeg A) = startNeg ((inducedRoots i).obj A) := by
  refine RootedGlobalChain.Hom.ext' ((inducedGlobal π A.chain).map_id) fun {D c} h h' =>
    AddMonoidHom.ext fun x => ?_
  obtain rfl := RootedGlobalChain.eq_of_eq_lift_id h'
  let T := rootTwistAlong (N := L') (R := R) (L := L'.tensor (R.tensor R)) (.id _) (.refl _)
  by_cases hD : D.1.inputs = ∅
  · have e₁ : (startNeg A).root h = negHom (A.rootPoint D) :=
      (congrArg (· ≫ 𝟙 (A.rootPoint D)) (rootNegIf_pos hD _)).trans (Category.comp_id _)
    have e₂ : T.map (negHom (A.rootPoint D)) = negHom (T.obj (A.rootPoint D)) :=
      rootTwistAlong_map_negHom _ _ _
    exact (congrArg (fun m => (T.map m).root x) e₁).trans ((congrArg (fun m :
      T.obj (A.rootPoint D) ⟶ T.obj (A.rootPoint D) => m.root x) e₂).trans
        (cutNeg_root_pos h' hD x).symm)
  · have e₁ : (startNeg A).root h = 𝟙 (A.rootPoint D) :=
      (congrArg (· ≫ 𝟙 (A.rootPoint D)) (rootNegIf_neg hD _)).trans (Category.comp_id _)
    exact (congrArg (fun m => (T.map m).root x) e₁).trans ((congrArg (fun m :
      T.obj (A.rootPoint D) ⟶ T.obj (A.rootPoint D) => m.root x)
        (T.toFunctor.map_id (A.rootPoint D))).trans (cutNeg_root_neg h' hD x).symm)

end Signs

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {F' : AdjointForm k H'}
  {L' : StackLine (bunStack X (hopfGroup k H'))} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'}

section Canonical

variable [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
  (B : RootedColourChain.{u, u + 1} k H' X) (hB : hasSpinorCharts π 𝒜 F F' B.point.chain)
  (r : (chartedColour hH' (B := B.colourChain) hB).point ⟶ B.point)
  (hr : (RootedChainPoint.toChain k H' X).map r = 𝟙 B.point.chain)

include hr in
/-- A map from the canonical root over the identity of the chain is an isomorphism. -/
theorem isIso_of_toChain_eq : IsIso r :=
  have : IsIso ((RootedChainPoint.toChain k H' X).map r) := by
    rw [hr]
    exact IsIso.id B.point.chain
  (factorsUniquely_toChain.{u, u + 1} (X := X) hH').isIso r

/-- **An isomorphism from the canonical root**, over an operation with a colour as output. -/
def chartedIso : chartedColour hH' (B := B.colourChain) hB ≅ B :=
  have := isIso_of_toChain_eq hH' B hB r hr
  { hom := ⟨𝟙 B.operation, r, (congrArg (fun m => eqToHom _ ≫ ChainPoint.Hom.operation m ≫
      eqToHom _) hr).trans (𝟙 B.colourChain : B.colourChain ⟶ B.colourChain).operation_eq⟩
    inv := ⟨𝟙 B.operation, inv r, (congrArg (fun m => eqToHom _ ≫ ChainPoint.Hom.operation m ≫
      eqToHom _) (map_inv_of_map_eq (RootedChainPoint.toChain k H' X) r rfl hr)).trans
        (𝟙 B.colourChain : B.colourChain ⟶ B.colourChain).operation_eq⟩
    hom_inv_id := RootedColourChain.Hom.ext' (Category.id_comp _) (IsIso.hom_inv_id r)
    inv_hom_id := RootedColourChain.Hom.ext' (Category.id_comp _) (IsIso.inv_hom_id r) }

/-- It keeps the operation and the algebra. -/
theorem isHomLift_chartedIso_inv {T}
    (hT : (HeckeChain.toBase χ' hχ').obj ((colourChainInclusion χ' hχ').obj B) = T) :
    (HeckeChain.toBase χ' hχ').IsHomLift (𝟙 T)
      ((colourChainInclusion χ' hχ').map (chartedIso hH' B hB r hr).inv) := by
  subst hT
  have := isIso_of_toChain_eq hH' B hB r hr
  refine IsHomLift.of_fac' _ _ _ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
    (Category.id_comp _)).symm)
  exact Prod.ext rfl (congrArg ChainPoint.Hom.map
    (map_inv_of_map_eq (RootedChainPoint.toChain k H' X) r rfl hr))

end Canonical

section Restriction

variable [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {s : ℕ} {e : Fin 1 → Fin s}
  {a b : (actionFibre L' e).obj} (ha : hasSpinorCharts π 𝒜 F F' (colourDisc hG' a).point.chain)
  (hb : hasSpinorCharts π 𝒜 F F' (colourDisc hG' b).point.chain)
  (r : (chartedColour hH' (B := (colourDisc hG' a).colourChain) ha).point ⟶
    (colourDisc hG' a).point)
  (hr : (RootedChainPoint.toChain k H' X).map r = 𝟙 (colourDisc hG' a).point.chain)
  (r' : (chartedColour hH' (B := (colourDisc hG' b).colourChain) hb).point ⟶
    (colourDisc hG' b).point)
  (hr' : (RootedChainPoint.toChain k H' X).map r' = 𝟙 (colourDisc hG' b).point.chain)

/-- **The restriction of a chain to the disc of its colour, with the canonical root.** -/
def rootedCross :
    RootedCrossChain χ' a.1 (chartedColour hH' (B := (colourDisc hG' a).colourChain) ha) :=
  (crossDisc hG' a).postcomp hχ' (chartedIso hH' (colourDisc hG' a) ha r hr).inv

/-- It lies over one map of operations and keeps the algebra. -/
theorem isHomLift_rootedCross : (HeckeChain.toBase χ' hχ').IsHomLift
    (Prod.mkHom (toActing.{u} e) (𝟙 a.1.chain.algebra))
      (crossHom hχ' (rootedCross hH' hG' ha r hr)) := by
  let f := Prod.mkHom (toActing.{u} e) (𝟙 a.1.chain.algebra)
  have h₁ : (HeckeChain.toBase χ' hχ').IsHomLift f (toColourDisc hG' a) :=
    isHomLift_toColourDisc hG' a
  have h₂ := isHomLift_chartedIso_inv hH' (colourDisc hG' a) ha r hr
    (IsHomLift.codomain_eq (HeckeChain.toBase χ' hχ') f (toColourDisc hG' a))
  have h₃ : (HeckeChain.toBase χ' hχ').IsHomLift (f ≫ 𝟙 _) (toColourDisc hG' a ≫
    (colourChainInclusion χ' hχ').map (chartedIso hH' (colourDisc hG' a) ha r hr).inv) :=
      inferInstance
  rwa [Category.comp_id] at h₃

/-- It is natural. -/
theorem rootedCross_naturality (φ : a ⟶ b)
    (h : (chartedColourMap hH' ha hb (colourDiscMap hG' φ).colourChain).point ≫ r' =
      r ≫ (colourDiscMap hG' φ).point) :
    (rootedCross hH' hG' ha r hr).postcomp hχ'
        (chartedColourMap hH' ha hb (colourDiscMap hG' φ).colourChain) =
      (rootedCross hH' hG' hb r' hr').precomp φ.1 hχ' := by
  let d := colourDiscMap hG' φ
  let m := chartedColourMap hH' ha hb d.colourChain
  have h₁ : m ≫ (chartedIso hH' (colourDisc hG' b) hb r' hr').hom =
      (chartedIso hH' (colourDisc hG' a) ha r hr).hom ≫ d :=
    RootedColourChain.Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm) h
  have h₂ : (chartedIso hH' (colourDisc hG' a) ha r hr).inv ≫ m =
      d ≫ (chartedIso hH' (colourDisc hG' b) hb r' hr').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ((crossDisc hG' a).postcomp_comp hχ' _ m).symm.trans ((congrArg
    ((crossDisc hG' a).postcomp hχ') h₂).trans (((crossDisc hG' a).postcomp_comp hχ' d _).trans
      ((congrArg (RootedCrossChain.postcomp hχ' · _) (crossDisc_naturality hG' φ).symm).trans
        ((crossDisc hG' b).postcomp_precomp hχ' φ.1 _))))

/-- It changes its sign with the root. -/
theorem rootedCross_neg {r₀ : (chartedColour hH' (B := (colourDisc hG' a).colourChain) ha).point ⟶
      (colourDisc hG' a).point}
    (hr₀ : (RootedChainPoint.toChain k H' X).map r₀ = 𝟙 (colourDisc hG' a).point.chain)
    (h : r₀ = r ≫ markNeg _ 0) : rootedCross hH' hG' ha r₀ hr₀ =
      (rootedCross hH' hG' ha r hr).precomp (startNeg a.1) hχ' := by
  let m := colourNeg (colourDisc hG' a) 0
  let q := chartedIso hH' (colourDisc hG' a) ha r hr
  have h₁ : (chartedIso hH' (colourDisc hG' a) ha r₀ hr₀).hom = q.hom ≫ m :=
    RootedColourChain.Hom.ext' (Category.comp_id _).symm h
  have h₂ : (chartedIso hH' (colourDisc hG' a) ha r₀ hr₀).inv = m ≫ q.inv := by
    rw [← cancel_epi (chartedIso hH' (colourDisc hG' a) ha r₀ hr₀).hom, Iso.hom_inv_id, h₁,
      Category.assoc, ← Category.assoc m m, colourNeg_comp_self, Category.id_comp, Iso.hom_inv_id]
  exact (congrArg ((crossDisc hG' a).postcomp hχ') h₂).trans
    (((crossDisc hG' a).postcomp_comp hχ' m _).trans
      ((congrArg (RootedCrossChain.postcomp hχ' · _) (precomp_crossDisc hG' a).symm).trans
        ((crossDisc hG' a).postcomp_precomp hχ' (startNeg a.1) _)))

end Restriction

section Induced

variable [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {R : StackLine (bunStack X (hopfGroup k H'))} {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- A map of induced chains lies over the given map of operations and algebras. -/
theorem isHomLift_induced [ConnectedSpace (PrimeSpectrum H')] {hH' : IsReductive k H'}
    {A : RootedGlobalChain.{u, u + 1} L'}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H')} (hB : hasSpinorCharts π 𝒜 F F' B.chain)
    {y : RootedCrossChain χ' A (chartedColour hH' hB)}
    {Y : RootedCrossChain χ ((inducedRoots i).obj A) (inducedRootColour hH hB)}
    (hY : Y.chain = crossMap (inducedGlobal π A.chain) (induced π B.chain) y.chain) {T T'}
    {f : T ⟶ T'} (hy : (HeckeChain.toBase χ' hχ').IsHomLift f (crossHom hχ' y)) :
    (HeckeChain.toBase χ hχ).IsHomLift f (crossHom hχ Y) := by
  refine IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq (HeckeChain.toBase χ' hχ') f (crossHom hχ' y))
    (IsHomLift.codomain_eq (HeckeChain.toBase χ' hχ') f (crossHom hχ' y)) (Eq.trans ?_
      (IsHomLift.fac' (HeckeChain.toBase χ' hχ') f (crossHom hχ' y)))
  exact congrArg (fun c : CrossChain ((inducedRoots i).obj A).chain
    (inducedRootColour hH hB).colourChain => ((c.operation, c.map) :
      (RootedGlobalChain.toBase L).obj ((inducedRoots i).obj A) ⟶
        (RootedColourChain.toBase k H X).obj (inducedRootColour hH hB))) hY

variable {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))} {s : ℕ} {e : Fin 1 → Fin s}

variable (hG) in
/-- **A map to the induced chain with its canonical root** gives one map from there to the disc of
the induced chain with roots. -/
theorem existsUnique_discRoot {a : (actionFibre L' e).obj}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H')} {hB : hasSpinorCharts π 𝒜 F F' B.chain}
    {Y : RootedCrossChain χ ((inducedRoots i).obj a.1) (inducedRootColour hH hB)}
    (hY : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (toActing.{u} e) (𝟙 a.1.chain.algebra)) (crossHom hχ Y)) :
    ∃! ζ : inducedRootColour hH hB ⟶ colourDisc hG ((inducedFibre i _).obj a),
      (HeckeChain.toBase χ hχ).IsHomLift (𝟙 ((actingColour.{u} s).whole, a.1.chain.algebra))
        ((colourChainInclusion χ hχ).map ζ) ∧
      Y.postcomp hχ ζ = crossDisc hG ((inducedFibre i _).obj a) := by
  obtain ⟨ζ, ⟨hζ, h⟩, hu⟩ := existsUnique_factor_isHomLift
    (existsUnique_factor_of_leftFibrations hG) (crossHom hχ Y)
      (toColourDisc hG ((inducedFibre i _).obj a)) hY (by
        rw [Category.comp_id]
        exact isHomLift_toColourDisc hG ((inducedFibre i _).obj a))
  refine ⟨(colourChainInclusion χ hχ).preimage ζ, ⟨?_, ?_⟩, fun ζ' h' =>
    (colourChainInclusion χ hχ).map_injective ((hu _ h').trans (Functor.map_preimage _ ζ).symm)⟩
  · rw [Functor.map_preimage]
    exact hζ
  · exact (congrArg (crossHom hχ Y ≫ ·) (Functor.map_preimage _ ζ)).trans h

/-- On the chains with roots it lies over the identities. -/
theorem isHomLift_discRoot_point {a : (actionFibre L' e).obj} {b : (actionFibre L e).obj}
    {ha : hasSpinorCharts π 𝒜 F F' (colourDisc hG' a).point.chain}
    {ζ : inducedRootColour hH (B := (colourDisc hG' a).colourChain) ha ⟶ colourDisc hG b}
    {S : CommAlgCat.{u} k} (h : (HeckeChain.toBase χ hχ).IsHomLift
      (𝟙 ((actingColour.{u} s).whole, S)) ((colourChainInclusion χ hχ).map ζ)) :
    (RootedChainPoint.toBase k H X).IsHomLift (𝟙 (discOperation.{u}, S)) ζ.point :=
  have h' : (inducedRootColour hH (B := (colourDisc hG' a).colourChain) ha).operation =
    actingColour.{u} s := discPoint_obj_operation hG' s ((chainColour hG' e).obj a)
  isHomLift_point_of_eq h' (discPoint_obj_operation hG s ((chainColour hG e).obj b)) h

/-- **It is natural** in the chain on the curve. -/
theorem discRoot_naturality {a b : (actionFibre L' e).obj} (φ : a ⟶ b)
    {ha : hasSpinorCharts π 𝒜 F F' (colourDisc hG' a).point.chain}
    {hb : hasSpinorCharts π 𝒜 F F' (colourDisc hG' b).point.chain}
    {Y : RootedCrossChain χ ((inducedRoots i).obj a.1)
      (inducedRootColour hH (B := (colourDisc hG' a).colourChain) ha)}
    {Z : RootedCrossChain χ ((inducedRoots i).obj b.1)
      (inducedRootColour hH (B := (colourDisc hG' b).colourChain) hb)}
    (hYZ : Y.postcomp hχ (inducedRootColourMap hH ha hb (colourDiscMap hG' φ).colourChain) =
      Z.precomp ((inducedRoots i).map φ.1) hχ)
    (hY : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (toActing.{u} e) (𝟙 a.1.chain.algebra)) (crossHom hχ Y))
    {ζ : inducedRootColour hH (B := (colourDisc hG' a).colourChain) ha ⟶
      colourDisc hG ((inducedFibre i _).obj a)}
    (hζ : (HeckeChain.toBase χ hχ).IsHomLift (𝟙 ((actingColour.{u} s).whole, a.1.chain.algebra))
      ((colourChainInclusion χ hχ).map ζ))
    (hζ' : Y.postcomp hχ ζ = crossDisc hG ((inducedFibre i _).obj a))
    {ξ : inducedRootColour hH (B := (colourDisc hG' b).colourChain) hb ⟶
      colourDisc hG ((inducedFibre i _).obj b)}
    (hξ : (HeckeChain.toBase χ hχ).IsHomLift (𝟙 ((actingColour.{u} s).whole, b.1.chain.algebra))
      ((colourChainInclusion χ hχ).map ξ))
    (hξ' : Z.postcomp hχ ξ = crossDisc hG ((inducedFibre i _).obj b)) :
    inducedRootColourMap hH ha hb (colourDiscMap hG' φ).colourChain ≫ ξ =
      ζ ≫ colourDiscMap hG ((inducedFibre i _).map φ) := by
  let d := colourDiscMap hG' φ
  let m := inducedRootColourMap hH ha hb d.colourChain
  let n := colourDiscMap hG ((inducedFibre i _).map φ)
  let g : a.1.chain.algebra ⟶ b.1.chain.algebra := (actionFibre L' e).p.map φ
  let q := Prod.mkHom (𝟙 (actingColour.{u} s).whole) g
  have hd : (HeckeChain.toBase χ' hχ').IsHomLift q ((colourChainInclusion χ' hχ').map d) :=
    isHomLift_colourDiscMap hG' φ
  have hm : (HeckeChain.toBase χ hχ).IsHomLift q ((colourChainInclusion χ hχ).map m) :=
    IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (HeckeChain.toBase χ' hχ') q ((colourChainInclusion χ' hχ').map d))
      (IsHomLift.codomain_eq (HeckeChain.toBase χ' hχ') q ((colourChainInclusion χ' hχ').map d))
      (IsHomLift.fac' (HeckeChain.toBase χ' hχ') q ((colourChainInclusion χ' hχ').map d))
  have hn : (HeckeChain.toBase χ hχ).IsHomLift q ((colourChainInclusion χ hχ).map n) :=
    isHomLift_colourDiscMap hG ((inducedFibre i _).map φ)
  have h₁ : (HeckeChain.toBase χ hχ).IsHomLift q ((colourChainInclusion χ hχ).map (m ≫ ξ)) := by
    have : (HeckeChain.toBase χ hχ).IsHomLift (q ≫ 𝟙 _)
      ((colourChainInclusion χ hχ).map m ≫ (colourChainInclusion χ hχ).map ξ) := inferInstance
    rwa [Category.comp_id, ← Functor.map_comp] at this
  have h₂ : (HeckeChain.toBase χ hχ).IsHomLift q ((colourChainInclusion χ hχ).map (ζ ≫ n)) := by
    have : (HeckeChain.toBase χ hχ).IsHomLift (𝟙 _ ≫ q)
      ((colourChainInclusion χ hχ).map ζ ≫ (colourChainInclusion χ hχ).map n) := inferInstance
    rwa [Category.id_comp, ← Functor.map_comp] at this
  refine (colourChainInclusion χ hχ).map_injective ((existsUnique_factor_isHomLift
    (existsUnique_factor_of_leftFibrations hG) (g := q) (crossHom hχ Y)
      (crossHom hχ Y ≫ (colourChainInclusion χ hχ).map (m ≫ ξ)) hY inferInstance).unique
        ⟨h₁, rfl⟩ ⟨h₂, ?_⟩)
  exact (Y.postcomp_comp hχ ζ n).trans ((congrArg (RootedCrossChain.postcomp hχ · n) hζ').trans
    ((crossDisc_naturality hG ((inducedFibre i _).map φ)).symm.trans
      ((congrArg (RootedCrossChain.precomp ((inducedRoots i).map φ.1) · hχ) hξ').symm.trans
        ((Z.postcomp_precomp hχ ((inducedRoots i).map φ.1) ξ).symm.trans
          ((congrArg (RootedCrossChain.postcomp hχ · ξ) hYZ).symm.trans
            (Y.postcomp_comp hχ m ξ).symm)))))

/-- **It changes its sign** with the first root of the chain on the curve. -/
theorem discRoot_neg {a : (actionFibre L' e).obj}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H')} {hB : hasSpinorCharts π 𝒜 F F' B.chain}
    {Y Y' : RootedCrossChain χ ((inducedRoots i).obj a.1) (inducedRootColour hH hB)}
    (h : Y' = Y.precomp ((inducedRoots i).map (startNeg a.1)) hχ)
    {ζ ξ : inducedRootColour hH hB ⟶ colourDisc hG ((inducedFibre i _).obj a)} {T}
    (hζ : (HeckeChain.toBase χ hχ).IsHomLift (𝟙 T) ((colourChainInclusion χ hχ).map ζ))
    (hζ' : Y.postcomp hχ ζ = crossDisc hG ((inducedFibre i _).obj a))
    (hξ : (HeckeChain.toBase χ hχ).IsHomLift (𝟙 T) ((colourChainInclusion χ hχ).map ξ))
    (hξ' : Y'.postcomp hχ ξ = crossDisc hG ((inducedFibre i _).obj a)) :
    ξ = ζ ≫ colourNeg _ 0 := by
  let J := (inducedFibre i _).obj a
  let m := colourNeg (colourDisc hG J) 0
  have h₁ : Y'.postcomp hχ ζ = (crossDisc hG J).postcomp hχ m := by
    rw [h, Y.postcomp_precomp, hζ', inducedRoots_map_startNeg]
    exact precomp_crossDisc hG J
  have h₂ : (HeckeChain.toBase χ hχ).map ((colourChainInclusion χ hχ).map ξ) =
      (HeckeChain.toBase χ hχ).map ((colourChainInclusion χ hχ).map ζ) :=
    (IsHomLift.fac' (HeckeChain.toBase χ hχ) (𝟙 T) ((colourChainInclusion χ hχ).map ξ)).trans
      (IsHomLift.fac' (HeckeChain.toBase χ hχ) (𝟙 T) ((colourChainInclusion χ hχ).map ζ)).symm
  refine (colourChainInclusion χ hχ).map_injective (factor_ext
    (existsUnique_factor_of_leftFibrations hG) (crossHom hχ Y') (h₂.trans (Eq.trans ?_
      (((HeckeChain.toBase χ hχ).congr_map ((colourChainInclusion χ hχ).map_comp ζ m)).trans
        (Functor.map_comp _ _ _)).symm)) (hξ'.trans (Eq.trans ?_ (Y'.postcomp_comp hχ ζ m).symm)))
  · exact (Category.comp_id _).symm
  · exact ((congrArg (RootedCrossChain.postcomp hχ · m) h₁).trans
      (((crossDisc hG J).postcomp_comp hχ m m).symm.trans ((congrArg ((crossDisc hG J).postcomp hχ)
        (colourNeg_comp_self _ 0)).trans ((crossDisc hG J).postcomp_id hχ)))).symm

end Induced

end MainEquivalence
