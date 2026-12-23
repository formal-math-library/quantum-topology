import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots

/-!
# Chains with roots as roots of the first bundle

Let a map of operations have one cut in the target and one further cut in the source.  A chain with
roots over the source is a chain with a root at the lift of the cut and a root at the further cut.
So these chains are the gerbe of square roots at the further cut, and D-modules on them are those on
the gerbe.

## Main definitions

* `SatakeTheory.Tori.startRoots f D`

## Main results

* `SatakeTheory.Tori.isEquivalence_dmodPullback_startRoots`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) (D : GlobalCut ρ)

/-- The root at a cut of a chain with roots, over the chain with its other roots. -/
abbrev startRoots : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (squareRootGerbe (cutLine (L := L) f (fun _ : Fin 1 => D) 0)).toBasedCategory :=
  (curveRootFamily f fun _ : Fin 1 => D).toGerbe 0

variable {f D} (c : GlobalCut σ) (hD : ∀ D', D' = D ∨ D' = c.lift f)

include hD in
/-- Morphisms of chains with roots are those of their roots at the cuts. -/
theorem injective_startRoots_map (a b : (rootedCurveFibre L ρ).obj) :
    Function.Injective ((startRoots f D).map : (a ⟶ b) → _) := fun x y h => by
  have h₁ : (toRootedTarget f).map x = (toRootedTarget f).map y :=
    congrArg SquareRootPoint.Hom.point h
  refine hom_ext_rootHom (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h₁) fun D' => ?_
  obtain rfl | rfl := hD D'
  · exact SquareRootPoint.Hom.ext ((rootHom_point _ _).trans ((congrArg (cutFunctor D').map
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h₁)).trans (rootHom_point _ _).symm))
      (show ((startRoots f D').map x).root = ((startRoots f D').map y).root by rw [h])
  · have := isIso_transportRoot f c b
    refine (cancel_mono (transportRoot f c b)).1 ?_
    rw [← transportRoot_naturality, ← transportRoot_naturality]
    exact congrArg (fun s => transportRoot f c a ≫ rootHom s c)
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.snd h₁)

variable [Subsingleton (GlobalCut σ)] (hne : D ≠ c.lift f)

include hD hne in
/-- Maps of the roots at the cuts come from chains with roots. -/
theorem surjective_startRoots_map (a b : (rootedCurveFibre L ρ).obj) :
    Function.Surjective ((startRoots f D).map : (a ⟶ b) → _) := fun m => by
  classical
  let g : (toRootedTarget f).obj a ⟶ (toRootedTarget f).obj b := SquareRootPoint.Hom.point m
  obtain ⟨v, hv, hv'⟩ := exists_lowerHom f (fun _ : Fin 1 => D) 0 _ b g m rfl
  have hT := isIso_transportRoot f c b
  let v₀ : a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) (c.lift f)) ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) (c.lift f)) :=
    (transportRoot f c a ≫ rootHom g.snd c) ≫ @inv _ _ _ _ (transportRoot f c b) hT
  have hv₀ : v₀ ≫ transportRoot f c b = transportRoot f c a ≫ rootHom g.snd c :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ hT)).trans
      (Category.comp_id _))
  have hv₀p : v₀.point = (cutFunctor (c.lift f)).map g.fst := by
    have ht' := isIso_targetCut f c ((toRootedTarget f).obj b)
    refine (cancel_mono (targetCut f c ((toRootedTarget f).obj b))).1
      (Eq.trans ?_ (targetCut_naturality f c g).symm)
    refine (congrArg (v₀.point ≫ ·) (targetCut_toRootedTarget f c b)).trans
      ((SquareRootPoint.comp_point _ _).symm.trans ((congrArg SquareRootPoint.Hom.point hv₀).trans
        ((SquareRootPoint.comp_point _ _).trans
          (congrArg₂ (· ≫ ·) (targetCut_toRootedTarget f c a).symm (rootHom_point _ _)))))
  have hu : ∀ D', ∃ u : a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) D') ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) D'),
      u.point = (cutFunctor D').map g.fst ∧ (D' = D → u.root ≍ v.root) ∧
        (D' = c.lift f → u ≍ v₀) := fun D' => by
    by_cases h : D' = D
    · subst h
      exact ⟨v, hv, fun _ => HEq.rfl, fun h => (hne h).elim⟩
    · obtain rfl := (hD D').resolve_left h
      exact ⟨v₀, hv₀p, fun h' => (h h').elim, fun _ => HEq.rfl⟩
  choose u hup hu₁ hu₂ using hu
  obtain ⟨x, hx, hx'⟩ := exists_rootHom_eq (φ := g.fst) u hup
  have hg : (toRootedTarget f).map x = g := by
    refine ClassicalPrestack.FiberProductPoint.Hom.ext hx
      (hom_ext_rootHom_at c (forget_snd_eq f hx) ?_)
    have hTa := isIso_transportRoot f c a
    refine (cancel_epi (transportRoot f c a)).1 ((transportRoot_naturality f c x).trans ?_)
    exact (congrArg (· ≫ _) ((hx' _).trans (eq_of_heq (hu₂ _ rfl)))).trans hv₀
  refine ⟨x, SquareRootPoint.Hom.ext hg ?_⟩
  refine AddMonoidHom.ext fun z => ?_
  change (rootHom x D).root z = m.root z
  rw [hx', eq_of_heq (hu₁ _ rfl), hv']
  rfl

include hD hne in
/-- Every root at the cut is that of a chain with roots. -/
theorem exists_hom_startRoots (Q : SquareRootPoint (cutLine (L := L) f (fun _ : Fin 1 => D) 0)) :
    ∃ a : (rootedCurveFibre L ρ).obj, Nonempty ((startRoots f D).obj a ⟶ Q) := by
  let y : (rootedTarget f L).obj := Q.point
  have ht := isIso_targetCut f c y
  obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push
    (y.snd.1.rootPoint (cutAt ((forgetCurveRoots L σ).obj y.snd) c))
    (b := (cutFunctor (c.lift f)).obj y.fst) (@inv _ _ _ _ (targetCut f c y) ht)
  have hr : ∀ D', D' ∈ Set.range (fun _ : Fin 1 => D) ↔ D' ≠ c.lift f :=
    fun D' => ⟨fun ⟨_, h⟩ => h ▸ hne, fun h => ⟨0, ((hD D').resolve_right h).symm⟩⟩
  let R : RootAt L ((cutFunctor D).obj y.fst) :=
    ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩
  obtain ⟨A, h, he, e₁, he₁⟩ := exists_rootSource c f (fun _ : Fin 1 => D)
    (Function.injective_of_subsingleton _) hr y (fun _ => R) ⟨N, hN, sq, hs⟩
  obtain ⟨e, he⟩ := he 0
  obtain ⟨g, hg, hgr⟩ := exists_homToSource c f y A (eqToHom h.symm) (m ≫ e₁)
    ((congrArg (targetCut f c y ≫ ·) ((SquareRootPoint.comp_point _ _).trans
      (congrArg₂ (· ≫ ·) hm he₁))).trans (IsIso.hom_inv_id_assoc _ _))
  obtain ⟨ν, hνp, -⟩ := exists_liftHom f (fun _ : Fin 1 => D) 0
    ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩ A g e
    (he.trans (congrArg (cutFunctor D).map hg.symm))
  have hi : IsIso ν := isIso_of_isIso_map
      (Z := squareRootGerbe (cutLine (L := L) f (fun _ : Fin 1 => D) 0)) ν (by
    change IsIso ((rootedTarget f L).p.map ν.point)
    rw [hνp]
    exact @Functor.map_isIso _ _ _ _ _ _ (curveFibre X G ρ).p g.fst (isIso_of_eqToHom_map hg))
  exact ⟨A, ⟨@inv _ _ _ _ ν hi⟩⟩

include hD hne in
/-- **D-modules on the chains with roots are those on the gerbe of roots at the cut.** -/
theorem isEquivalence_dmodPullback_startRoots [Algebra ℚ k] :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (startRoots (L := L) f D)) :=
  ClassicalPrestack.isEquivalence_dmodPullback_of_clopen _
    (fun a b _ _ => ⟨injective_startRoots_map c hD a b, surjective_startRoots_map c hD hne a b⟩)
    fun _ _ => ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl,
      fun _ b _ _ _ => exists_hom_startRoots c hD hne b⟩

end SatakeTheory.Tori

end
