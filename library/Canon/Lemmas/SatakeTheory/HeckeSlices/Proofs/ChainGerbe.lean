import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedChains
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainSlice
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartCentre

/-!
# Chains with a given last bundle as modifications with roots

The chains by which one colour acts, with roots, whose last bundle with its root is given, are the
modifications of this bundle with a root at the bundle before.

## Main definitions

* `SatakeTheory.HeckeSlices.chainGerbe`: the modification of a chain with the root at its first
  bundle.

## Main results

* `SatakeTheory.HeckeSlices.isPointEquivalence_chainGerbe`
* `SatakeTheory.HeckeSlices.exists_startCentre_chainGerbe`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry LanglandsSpectral
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsProj)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (b : (squareRootGerbe L).obj)

section Step

variable {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}
  (h : IsStep l) (x : ULift.{u} (Fin ρ.tgt.size) →
    ((algSpec (CommRingCat.of k)).obj (op (bundleAt b).algebra) ⟶ X))

omit [IsAlgClosed k] in
/-- The bundle before the modification of a chain is its first one. -/
theorem heckeSource_map_chainStep {a a' : (rootedCurveFibre L ρ).obj} (φ : a ⟶ a') :
    (rootHom φ (GlobalCut.start ρ)).point =
      (heckeSource X (hopfGroup k H) ι).map ((chainStep L h).map φ) :=
  rootHom_point φ (GlobalCut.start ρ)

/-- The bundle before the modification of a point of the slice. -/
abbrev stepSource : (Hecke.targetSlice (bundleAt b) fun i => x ⟨l i⟩).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory :=
  (elementsProj _ _).comp (heckeSource X (hopfGroup k H) ι)

/-- The root at the first bundle of a chain, over its modification. -/
def startRoot (z : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).obj) :
    SquareRootPoint (L.pullback (stepSource (l := l) b x)) :=
  let P := (rootFunctor L (GlobalCut.start ρ)).obj z.1
  ⟨(chainSlice b x h).obj z, P.root, P.invertible, P.square, P.square_surjective⟩

/-- **The modification of a chain with the root at its first bundle.** -/
def chainGerbe : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).toBasedCategory ⥤ᵇ
    (squareRootGerbe (L.pullback (stepSource (l := l) b x))).toBasedCategory where
  obj z := startRoot b h x z
  map {z z'} φ :=
    (⟨(chainSlice b x h).map φ, (rootHom φ.1 (GlobalCut.start ρ)).root,
      root_smul_of_point_eq _ (heckeSource_map_chainStep h φ.1),
      (rootHom φ.1 (GlobalCut.start ρ)).span_range_root,
      map_square_of_point_eq _ (heckeSource_map_chainStep h φ.1)⟩ :
        SquareRootPoint.Hom (startRoot b h x z) (startRoot b h x z'))
  map_id z := SquareRootPoint.Hom.ext ((chainSlice b x h).map_id z)
    (AddMonoidHom.ext fun y => DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root
      ((rootFunctor L (GlobalCut.start ρ)).map_id z.1)) y)
  map_comp φ ψ := SquareRootPoint.Hom.ext ((chainSlice b x h).map_comp φ ψ)
    (AddMonoidHom.ext fun y => DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root
      ((rootFunctor L (GlobalCut.start ρ)).map_comp φ.1 ψ.1)) y)
  w := rfl

section Equivalence

variable {b h x}

omit [IsAlgClosed k] in
/-- Morphisms over one map of algebras that agree after a morphism agree. -/
private theorem hom_ext_of_factor {V : ClassicalPrestack k} {t a a' : V.obj} {m : t ⟶ a}
    {n : t ⟶ a'} {f g : a ⟶ a'} (hf : m ≫ f = n) (hg : m ≫ g = n) (hp : V.p.map f = V.p.map g) :
    f = g :=
  (V.existsUnique_factor m n (V.p.map g) ((V.p.map_comp m g).symm.trans
    (congrArg (fun q => V.p.map q) hg))).unique ⟨hp, hf⟩ ⟨rfl, hg⟩

omit [IsAlgClosed k] in
/-- The map of algebras of the last bundle and the tuple of a morphism of chains is that of its
modification. -/
private theorem map_cutTuple_map {a a' : (rootedCurveFibre L ρ).obj} (φ : a ⟶ a') :
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).p.map
      ((cutTuple L (finish ρ)).map φ) =
        (heckeStack X (hopfGroup k H) ι).p.map ((chainStep L h).map φ) :=
  congrArg (fun m => (bunStack X (hopfGroup k H)).p.map m) (rootHom_point φ (finish ρ))

/-- A morphism of chains with a given last bundle is determined by that of its modifications with a
root. -/
private theorem chainGerbe_map_injective
    {z z' : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).obj} {φ ψ : z ⟶ z'}
    (e : (chainGerbe b h x).map φ = (chainGerbe b h x).map ψ) : φ = ψ := by
  have e₁ : (chainStep L h).map φ.1 = (chainStep L h).map ψ.1 :=
    congrArg Subtype.val (congrArg SquareRootPoint.Hom.point e)
  have e₂ : (rootHom φ.1 (GlobalCut.start ρ)).root = (rootHom ψ.1 (GlobalCut.start ρ)).root :=
    congrArg (fun m : (startRoot b h x z) ⟶ (startRoot b h x z') => SquareRootPoint.Hom.root m) e
  have e₀ : (cutTuple L (finish ρ)).map φ.1 = (cutTuple L (finish ρ)).map ψ.1 :=
    hom_ext_of_factor φ.2 ψ.2 ((map_cutTuple_map φ.1).trans
      ((congrArg (fun m => (heckeStack X (hopfGroup k H) ι).p.map m) e₁).trans
        (map_cutTuple_map ψ.1).symm))
  refine CategoryOfElements.ext _ _ _ (hom_ext_rootHom (stepFunctor_map_injective h e₁) fun D => ?_)
  rcases h.eq_start_or_eq_finish D with rfl | rfl
  · refine SquareRootPoint.Hom.ext ?_ e₂
    exact (heckeSource_map_chainStep h φ.1).trans ((congrArg (fun m =>
      (heckeSource X (hopfGroup k H) ι).map m) e₁).trans (heckeSource_map_chainStep h ψ.1).symm)
  · exact congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₀

/-- Every morphism of the modifications with a root is that of chains. -/
private theorem chainGerbe_map_surjective
    {z z' : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).obj}
    (m : (chainGerbe b h x).obj z ⟶ (chainGerbe b h x).obj z') :
    ∃ φ : z ⟶ z', (chainGerbe b h x).map φ = m := by
  let n : startRoot b h x z ⟶ startRoot b h x z' := m
  let μ : (chainSlice b x h).obj z ⟶ (chainSlice b x h).obj z' := n.point
  let m₂ : (chainStep L h).obj z.1 ⟶ (chainStep L h).obj z'.1 := μ.1
  have hb : (squareRootGerbeProj L).map (ClassicalPrestack.FiberProductPoint.Hom.fst z.2) ≫
      (heckeModified X (hopfGroup k H) ι).map m₂ =
        (squareRootGerbeProj L).map (ClassicalPrestack.FiberProductPoint.Hom.fst z'.2) :=
    congrArg Subtype.val μ.2
  obtain ⟨χ, ⟨hχ, hz⟩, -⟩ := ((squareRootGerbe L).prod
    (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).existsUnique_factor z.2 z'.2
      ((heckeStack X (hopfGroup k H) ι).p.map m₂)
      (congrArg (fun q => (bunStack X (hopfGroup k H)).p.map q) hb)
  have hχ₁ : (squareRootGerbeProj L).map (ClassicalPrestack.FiberProductPoint.Hom.fst χ) =
      (heckeModified X (hopfGroup k H) ι).map m₂ :=
    hom_ext_of_factor (congrArg (fun q => (squareRootGerbeProj L).map
      (ClassicalPrestack.FiberProductPoint.Hom.fst q)) hz) hb hχ
  let r (a : (rootedCurveFibre L ρ).obj) : SquareRootPoint L :=
    (rootFunctor L (GlobalCut.start ρ)).obj a
  let m₀ : r z.1 ⟶ r z'.1 := ⟨(heckeSource X (hopfGroup k H) ι).map m₂, n.root, n.root_smul,
    n.span_range_root, n.map_square⟩
  let m₁ : (rootFunctor L (finish ρ)).obj z.1 ⟶ (rootFunctor L (finish ρ)).obj z'.1 :=
    ClassicalPrestack.FiberProductPoint.Hom.fst χ
  let T (a : (rootedCurveFibre L ρ).obj) : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj :=
    (tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj a)
  let τ : T z.1 ⟶ T z'.1 := ClassicalPrestack.FiberProductPoint.Hom.snd χ
  have hτ : HeckePoint.Hom.map m₂ = τ.val := hχ.symm.trans
    ((Category.comp_id _).symm.trans ((ClassicalPrestack.FiberProductPoint.Hom.w χ).trans
      (Category.id_comp _)))
  let M : (chainRoots L h).obj z.1 ⟶ (chainRoots L h).obj z'.1 :=
    ⟨⟨⟨m₂, m₁, (Category.comp_id _).trans (hχ₁.symm.trans (Category.id_comp _).symm)⟩, m₀,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩, τ, by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact CategoryOfElements.ext _ _ _ hτ⟩
  obtain ⟨φ, hφ⟩ := ((isPointEquivalence_chainRoots L h).1 z.1 z'.1).2 M
  have e₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst hφ
  have e₂ : (rootFunctor L (finish ρ)).map φ = m₁ :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₁)
  have e₃ : (chainStep L h).map φ = m₂ :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.fst
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e₁)
  have e₀ : (rootFunctor L (GlobalCut.start ρ)).map φ = m₀ :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e₁
  have eτ : (tupleFunctor X (hopfGroup k H) ρ).map ((forgetCurveRoots L ρ).map φ) = τ :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd hφ
  have eχ : (cutTuple L (finish ρ)).map φ = χ := ClassicalPrestack.FiberProductPoint.Hom.ext e₂ eτ
  refine ⟨CategoryOfElements.homMk _ _ φ ((congrArg (z.2 ≫ ·) eχ).trans hz),
    SquareRootPoint.Hom.ext (CategoryOfElements.ext _ _ _ e₃) ?_⟩
  exact congrArg (fun q : r z.1 ⟶ r z'.1 => SquareRootPoint.Hom.root q) e₀

/-- Every modification with a root is that of a chain. -/
private theorem reachesPoints_chainGerbe :
    LanglandsTheory.BunPicard.ReachesPoints (chainGerbe b h x) :=
  reachesPoints_of_exists_hom fun y => by
    obtain ⟨⟨⟨R, pts, S, Q, β⟩, ν, hν⟩, N, hN, s, hs⟩ := y
    change BunPoint.Hom (bundleAt b) ⟨R, Q⟩ at ν
    change pts = paramTuple (fun i => x ⟨l i⟩) ν.map.hom at hν
    subst hν
    let x' (j : Fin ρ.tgt.size) : testScheme R ⟶ X := testHom ν.map ≫ x ⟨j⟩
    let P : HeckePoint X (hopfGroup k H) ι := ⟨R, fun i => x' (l i), S, Q, β⟩
    let γ : SquareRootPoint L := ⟨(heckeSource X (hopfGroup k H) ι).obj P, N, hN, s, hs⟩
    obtain ⟨a, e, g, n₀, n₁, hg, hx, hn₀, hn₁⟩ := exists_rootedChain L h x' β γ b (𝟙 _) ν
    have hn₀' := hn₀.trans (Category.id_comp _)
    let τ : @Quiver.Hom (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj _
        ⟨(bundleAt b).algebra, x⟩
        ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj a)) :=
      ⟨ν.map ≫ eqToHom e, funext fun j => Eq.trans (Eq.trans (congrArg (· ≫ x j)
        (PuncturedDiscData.testHom_comp _ _)) (Category.assoc _ _ _)) (hx j.down).symm⟩
    have hw : (bunStack X (hopfGroup k H)).p.map n₁.point = τ.val :=
      (congrArg (fun m => (bunStack X (hopfGroup k H)).p.map m) hn₁).trans
        (congrArg (ν.map ≫ ·) hg)
    let z : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).obj :=
      ⟨a, ⟨n₁, τ, (Category.comp_id _).trans (hw.trans (Category.id_comp _).symm)⟩⟩
    let Y : SquareRootPoint (L.pullback (stepSource (l := l) b x)) :=
      ⟨⟨P, ν, rfl⟩, N, hN, s, hs⟩
    let μ : Y.point ⟶ (chainSlice b x h).obj z :=
      CategoryOfElements.homMk _ _ g (Subtype.ext hn₁.symm)
    let φ : Y ⟶ startRoot b h x z := ⟨μ, n₀.root, root_smul_of_point_eq n₀ hn₀',
      n₀.span_range_root, map_square_of_point_eq n₀ hn₀'⟩
    exact ⟨z, φ, IsHomLift.of_fac' _ _ _ rfl e.symm (hg.trans (by simp; rfl))⟩

end Equivalence

/-- **Chains with a given last bundle are modifications with a root.** -/
theorem isPointEquivalence_chainGerbe : IsPointEquivalence (chainGerbe b h x) :=
  ⟨fun _ _ => ⟨fun _ _ => chainGerbe_map_injective, chainGerbe_map_surjective⟩,
    reachesPoints_chainGerbe⟩

/-- **The change of the sign of a root is that at the first bundle.** -/
theorem exists_startCentre_chainGerbe (z : (sliceTotal (cutTuple L (finish ρ)) (tupleAt b x)).obj) :
    ∃ φ : z ⟶ z, φ.1 = (startCentre L ρ).1.app z.1 ∧
      (chainGerbe b h x).map φ = (gerbeCentre _).1.app ((chainGerbe b h x).obj z) := by
  have hf : (finish ρ).1.inputs ≠ ∅ := by
    obtain ⟨a, ha, -⟩ := h.exists_actingInputs
    have h₁ : a ∈ (finish ρ).1.inputs := ha.ge (Set.mem_singleton a)
    exact Set.Nonempty.ne_empty ⟨a, h₁⟩
  have e₀ : (cutTuple L (finish ρ)).map ((startCentre L ρ).1.app z.1) = 𝟙 _ :=
    ClassicalPrestack.FiberProductPoint.Hom.ext (rootHom_startCentre_of_nonempty z.1 hf)
      (CategoryOfElements.ext _ _ _ rfl)
  have e₁ : (chainStep L h).map ((startCentre L ρ).1.app z.1) = 𝟙 _ :=
    (stepFunctor X H h).map_id ((forgetCurveRoots L ρ).obj z.1)
  have e₂ := congrArg (fun m => SquareRootPoint.Hom.root m) (rootHom_startCentre_start z.1)
  exact ⟨CategoryOfElements.homMk _ _ ((startCentre L ρ).1.app z.1)
    ((congrArg (z.2 ≫ ·) e₀).trans (Category.comp_id _)), rfl,
      SquareRootPoint.Hom.ext (CategoryOfElements.ext _ _ _ e₁) e₂⟩

end Step

end SatakeTheory.HeckeSlices
