import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoproductCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SeparatedPushes

/-!
# Coefficients of sheaves that live where two bundles with a push agree

Let the bundles of two types have pushes to bundles of a third type. Fix a bundle of the first type,
and a bundle of the second one with the same push. Sheaves on pairs of bundles of these types with
one push that live where the second bundle is the fixed one have coefficients over the first one:
these are the values at the fixed pair, twisted by the function of the second type.

## Main result

* `MainEquivalence.TypePush.SectionMap.nonempty_colourCoefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedFunctor)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.OneLabel SatakeTheory.MainEquivalence

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The inverse of a conjugate isomorphism. -/
theorem comp_inv_conjugate {C : Type*} [Category* C] {A B A' B' : C} (e : A ≅ A') (q : A ≅ B)
    (f : B ⟶ B') [IsIso f] : f ≫ inv (e.symm ≪≫ q ≪≫ asIso f).hom = q.inv ≫ e.hom := by
  simp

/-- Maps out of an object through conjugate isomorphisms. -/
theorem comp_eq_of_conjugate {C : Type*} [Category* C] {S A B A' B' D : C} {a : S ⟶ A} {b : S ⟶ B}
    {q : A ≅ B} (hq : a ≫ q.hom = b) {f : B ⟶ B'} {h : B' ⟶ A'} {e : A ⟶ A'}
    (hf : f ≫ h = q.inv ≫ e) {l : A' ⟶ D} {d : S ⟶ D} (hl : (a ≫ e) ≫ l = d) :
    b ≫ f ≫ h ≫ l = d := by
  rw [← hq, reassoc_of% hf, Category.assoc, q.hom_inv_id_assoc, ← hl, Category.assoc]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X P M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom]
  [Flat M.hom] [LocallyOfFinitePresentation M.hom] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ} {m : ℕ}
  (hs : s.HasDegree m)
  -- two types with one push
  {c₀ c : Contraction P} {c₀' c' : Contraction M} (hc₀' : c₀'.act = snd _ _)
  (hc₀ : c₀.IsCompatible c₀' π) {V₀ V V₁ : BunPoint X M} {t₀ : TypePush c₀' V₀ V₁}
  {t : TypePush c' V V₁} (r₀ : t₀.SectionMap s) (r : t.SectionMap s) [IsIso r₀.base]
  {E₁ : BundlesOfType X π V₁} {g : E₁.right.algebra ⟶ S} {j : P ⟶ hopfGroup k H} [IsMonHom j]
  [IsClosedImmersion j.left]
  (hg₀ : ∀ {E : BundlesOfType X π V₀} (p : t₀.Push c₀ E E₁), g ≫ r₀.base ≫ E.hom.map = p.base)
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₁), g ≫ r.base ≫ E.hom.map = p.base)
  -- canonical roots
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {z : (t.pushPrestack c E₁).obj} {y z₀ d : (t₀.pushPrestack c₀ E₁).obj}

include hs hc₀' hc₀

/-- **Coefficients of sheaves on pairs** that live where two bundles with a push agree. -/
theorem TypePush.SectionMap.nonempty_colourCoefficient_iso {u : y ⟶ d} {v : z₀ ⟶ d}
    (hd : ∀ {w : (t₀.pushPrestack c₀ E₁).obj} (f : y ⟶ w) (g : z₀ ⟶ w),
      ∃! h : d ⟶ w, u ≫ h = f ∧ v ≫ h = g)
    (q : z.1.right.algebra ≅ y.1.right.algebra)
    (hq : (r.base ≫ z.1.hom.map) ≫ q.hom = r₀.base ≫ y.1.hom.map)
    {σ : FiberProductPoint (fiberProductSnd (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₁.right) g))) (fiberProductSnd _ _)}
    {l : r.rootedPair hg i z ⟶ σ.fst} {e : r₀.rootedPair hg₀ i y ≅ σ.snd}
    (hl : (fiberProduct _ _).p.map l = ((i.hom.app z.1.right).map ≫ q.hom ≫
      (i.inv.app y.1.right).map) ≫ (fiberProduct _ _).p.map e.hom ≫ eqToHom σ.base_eq)
    (p : FamilyProduct (r.rootedPair hg i z) (r₀.rootedPair hg₀ i z₀)) {n : ℕ}
    {x : Fin n → z₀.1.right.algebra} (hx : IsFreeExtension (r₀.base ≫ z₀.1.hom.map) x) {a : ℕ}
    {x' : Fin a → d.1.right.algebra} (hx' : IsFreeExtension u.1.right.map x')
    {O : Set (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (hO : ∀ (a : (rootedPairsOff L s.partToBase s.partToCurve).obj) (u : p.pair ⟶ a),
      (∀ {w : (t₀.pushPrestack c₀ E₁).obj} (f : y ⟶ w) (n : z₀ ⟶ w)
        (ε : (rootedPairsOff L s.partToBase s.partToCurve).p.obj a ⟶ w.1.right.algebra),
          f.1.right.map = (q.inv ≫ (i.inv.app z.1.right).map ≫ p.fromLeft) ≫
            (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
          n.1.right.map = ((i.inv.app z₀.1.right).map ≫ p.fromRight) ≫
            (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
              ¬ Nontrivial w.1.right.algebra) → a ∈ O)
    {ψ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    [hz : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r.root i z.1))]
    [Algebra.Smooth k ((fiberProduct _ _).p.obj p.pair)]
    [Algebra.Smooth k ((fiberProduct _ _).p.obj ((pairsOver _ _ _).obj σ))] :
    Nonempty ((zeroColours O).ι ⋙ colourCoefficient
        (S := (squareRootGerbe (lineOver L S)).p.obj (r.root i z.1)) p.pair p.fromLeft
          (p.fromRight ((i.inv.app z₀.1.right).map (ψ z₀.1))) ≅
      (zeroColours O).ι ⋙ colourCoefficient
        (S := (squareRootGerbe (lineOver L S)).p.obj (r.root i z.1)) ((pairsOver _ _ _).obj σ)
          ((fiberProduct _ _).p.map l) (eqToHom σ.base_eq ((fiberProduct _ _).p.map e.hom
            ((i.inv.app y.1.right).map (ψ y.1)))) ⋙ shiftFunctor _ (2 * a - 2 * n : ℤ)) := by
  let Q := t₀.pushPrestack c₀ E₁
  have hQ : Q.p.Faithful := r₀.faithful_pushPrestack j hg₀ hs
  let α (w : Q.obj) : Q.p.obj w ⟶ (fiberProduct _ _).p.obj (r₀.rootedPair hg₀ i w) :=
    (i.inv.app w.1.right).map
  have hα (w : Q.obj) : IsIso (α w) :=
    ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app w.1.right)).isIso_hom
  have hn {w w' : Q.obj} (f : w ⟶ w') : α w ≫ (fiberProduct _ _).p.map (r₀.rootedPairMap hg₀ i f) =
      Q.p.map f ≫ α w' := congrArg BunPoint.Hom.map (i.inv.naturality f.1.right).symm
  let α' : z.1.right.algebra ≅ (fiberProduct _ _).p.obj (r.rootedPair hg i z) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.symm.app z.1.right)
  let q' := α'.symm ≪≫ q ≪≫ @asIso _ _ _ _ (α y) (hα y)
  have hq₂ : α y ≫ inv q'.hom = q.inv ≫ α'.hom :=
    @comp_inv_conjugate _ _ _ _ _ _ α' q (α y) (hα y)
  obtain ⟨I, hI⟩ := r₀.exists_ideal_hom j hg₀ hs hc₀' hc₀ (y := y) (z := z₀)
    (φ := α y ≫ inv q'.hom ≫ (fiberProduct _ _).p.map p.left)
    (ζ := α z₀ ≫ (fiberProduct _ _).p.map p.right ≫ eqToHom p.point.base_eq) (by
      have e₁ := (r.fromBase_rootedPair hg i z).trans (Category.assoc _ _ _).symm
      have e₂ := (r₀.fromBase_rootedPair hg₀ i z₀).trans (Category.assoc _ _ _).symm
      exact comp_eq_of_conjugate hq hq₂ ((congrArg (· ≫ _) e₁).symm.trans (p.isPushout.w.trans
        ((congrArg (· ≫ _) e₂).trans (Category.assoc _ _ _)))))
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (r.rootedPair hg i z).fst) := hz
  refine p.nonempty_colourCoefficient_iso_of_coproduct hd (r₀.rootedPairMap hg₀ i u)
    (r₀.rootedPairMap hg₀ i v) (α d) (hn u) (hn v) q'.hom hl (I := I) (fun {w} n ε h => ?_)
      (x := fun t => α z₀ (x t)) ?_ (v := fun t => α d (x' t)) ?_ (fun a ε h => hO a ε ?_) ?_
  · exact hI n ε h
  · exact hx.of_iso (.refl S) (@asIso _ _ _ _ (α z₀) (hα z₀)) ((Category.id_comp _).trans
      ((r₀.fromBase_rootedPair hg₀ i z₀).trans (Category.assoc _ _ _).symm))
  · exact isFreeExtension_map_root i u.1.right hx'
  · have e₁ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.fromLeft) hq₂).trans
      (Category.assoc _ _ _))
    exact fun {_} f n ε' hf hn' => h f n ε' (hf.trans (congrArg (· ≫ _) e₁.symm)) hn'
  · have e₁ {w : Q.obj} (f : w ⟶ d) : (fiberProduct _ _).p.map (r₀.rootedPairMap hg₀ i f)
        (α w (ψ w.1)) = α d (ψ d.1) :=
      (congrArg (fun h => h.hom (ψ w.1)) (hn f)).trans (congrArg (α d) (hψ f.1))
    exact (e₁ v).trans (e₁ u).symm

end MainEquivalence

end
