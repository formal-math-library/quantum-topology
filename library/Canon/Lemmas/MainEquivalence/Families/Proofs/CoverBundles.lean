import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverEnds
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairImages

/-!
# Images of the chains of pairs over a cover

Pairs of bundles over a cover that agree on a part of the curve are chains in which a colour acts at
the points of the cover, and the permutations of these points act on them.  They have images over
all operations of this action such that over the operations of the module the images are the chains
of the second bundles with these points, and over those of the module beside the colour the chains
of the first bundles.

## Main results

* `SatakeTheory.MainEquivalence.isPlaced_finish`, `SatakeTheory.MainEquivalence.isPlaced_start`: these
  operations start at the ends of the chains.
* `SatakeTheory.MainEquivalence.exists_coverImages`: the images.
* `SatakeTheory.MainEquivalence.Deck.along_actedPoints`: their points.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open DerivedGeometry (ClassicalPrestack Prestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.HeckeActionOperad (toFinPtd)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {κ : Type u} {z : κ → ((algSpec (.of k)).obj (op R) ⟶ X)}

variable (z) in
/-- Values of a tuple of points over an affine scheme. -/
theorem pointsOver_obj (A : CommAlgCat.{u} k) (f : R ⟶ A) :
    (pointsOver z).obj ⟨A, f⟩ = ⟨A, fun i => (algSpec (.of k)).map f.op ≫ z i⟩ :=
  rfl

/-- **Maps of the base that permute labelled points.** -/
theorem pointsOver_obj_of_permute {s : κ → κ}
    {b : (affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    (h : ∀ i, (algSpec (.of k)).map (affineMap b).op ≫ z i = z (s i)) (a : (affineBase R).obj) :
    (pointsOver z).obj (b.obj a) = (pointsStackMap X s).obj ((pointsOver z).obj a) := by
  have e : b.obj a = ⟨a.1, affineMap b ≫ a.2⟩ :=
    (obj_eq_fromBase b a).trans (congrArg (Sigma.mk a.1)
      ((fromBase_comp_affine (BasedFunctor.id _) b a).trans
        (congrArg (affineMap b ≫ ·) (Category.comp_id a.2))))
  refine (congrArg (pointsOver z).obj e).trans ((pointsOver_obj z _ _).trans ?_)
  have e' : (pointsStackMap X s).obj ((pointsOver z).obj a) =
      ⟨a.1, fun i => (algSpec (.of k)).map a.2.op ≫ z (s i)⟩ := rfl
  refine Eq.trans ?_ e'.symm
  refine congrArg (fun w => Sigma.mk a.1 w) (funext fun i => ?_)
  rw [op_comp, Functor.map_comp, Category.assoc, h]

end

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : Type} [Group S] {S₀ : Type (u + 1)} [Category.{0} S₀] {F : S₀ ⥤ HeckeActionOperad.{u + 1}}
  {h : Deck.Action S F} {e₀ e₁ : S₀} {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁}
  {hr : ∀ (σ : S) (e : S₀) (r : Fin (HeckeActionOperad.toFinPtd.obj (F.obj e)).card),
    InfinityCat.positionMap HeckeActionOperad.toFinPtd ((h.act σ).app e ≫ F.map (he₁.from e)) r =
      some (ModuleOperation.modulePosition (F.obj e₁))}
  {P : ClassicalPrestack k} {c : Deck.ActedChains he₀ he₁ hr (HeckeChain.toBase χ hχ) P.p}
  {E : Deck.BaseImages c} {hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ}
  {I : Type (u + 1)} [Category.{0} I]
  {T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd)} {m : ℕ}
  {Λ : IdleLabels.{u} I m} {Y : P.toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).toBasedCategory}

/-- **Points of images that are chains of bundles** are constant points at these bundles. -/
theorem Deck.along_actedPoints
    (hΓ : Λ.operation ⋙ ModuleOperation.toOperation =
      T ⋙ Operation.along (Deck.functor h) HeckeActionOperad.toFinPtd)
    (e : T.prod (𝟭 P.obj) ⋙ E.acted.functor hp c.chain_comp =
      (𝟭 I).prod Y.toFunctor ⋙ Λ.chains χ hχ) :
    nerveMap T ▷ _ ≫ Deck.actedPoints (isPullback_globalChains χ hχ) hp E =
      _ ◁ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Y) ≫ Λ.points χ hχ := by
  have hΦ : (T.prod (𝟭 P.obj) ⋙ E.acted.functor hp c.chain_comp) ⋙ HeckeChain.toBase χ hχ =
      (T ⋙ Operation.along (Deck.functor h) HeckeActionOperad.toFinPtd).prod P.p :=
    congrArg (T.prod (𝟭 P.obj) ⋙ ·) (E.acted.functor_comp hp c.chain_comp)
  have h₁ := map_chainPoints (isPullback_globalChains χ hχ) (E.acted.functor_comp hp c.chain_comp) T
    (BasedFunctor.id P.toBasedCategory) hΦ rfl rfl
  have h₂ := map_chainPoints (isPullback_globalChains χ hχ) (Λ.chains_comp χ hχ) (𝟭 I) Y hΦ hΓ
    e.symm
  exact h₁.trans h₂.symm

end Points

section Places

variable {n : ℕ}

/-- **Operations of the module start where the chains end.** -/
theorem isPlaced_finish {b : Deck.BaseOperation toFinPtd (labelsAction.{u + 1} n)}
    (h : b.src = ⟨1⟩) :
    IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction (finish _) b := by
  obtain ⟨src, ⟨t⟩, σ, f, r⟩ := b
  obtain rfl : src = ⟨1⟩ := h
  obtain rfl : t = 1 := Fin.eq_one_of_ne_zero t fun h => by
    subst h
    exact absurd (leOfHom f) (by decide)
  refine ⟨Subsingleton.elim (α := Fin 1) _ _, Set.eq_empty_of_forall_notMem fun a _ => Fin.elim0 a,
    Subtype.ext (GlobalNode.ext (Set.ext fun a => ⟨fun ha => ⟨ha, Or.inl ?_⟩, fun ha => ha.1⟩)
      (Set.image_empty _).symm)⟩
  exact (rfl : ((colourAction.{u + 1} n id).act a).isSome = true)

/-- **Operations of the module beside the colour start where the chains start.** -/
theorem isPlaced_start {b : Deck.BaseOperation toFinPtd (labelsAction.{u + 1} n)} (h : b.tgt = ⟨0⟩)
    (h' : b.root = ModuleOperation.modulePosition _) :
    IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction (GlobalCut.start _) b := by
  obtain ⟨⟨s⟩, tgt, σ, f, r⟩ := b
  obtain rfl : tgt = ⟨0⟩ := h
  obtain rfl : s = 0 := le_antisymm (leOfHom f) (Fin.zero_le s)
  refine ⟨h', Set.eq_empty_of_forall_notMem fun a ha => ?_,
    Subtype.ext (GlobalNode.ext (Set.ext fun a => ⟨fun ha => ha.elim, fun ha => ?_⟩)
      (Set.image_empty _).symm)⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim (α := (0 : Fin 2) ⟶ 0) _ _
    have h : (permuteBeside.{u + 1} σ⁻¹ ≫ 𝟙 _).act a = none := by
      rw [Category.comp_id]
      rfl
    exact (Bool.false_ne_true ((congrArg Option.isSome h).symm.trans ha.1)).elim
  · obtain ⟨-, ha | ⟨_, -, ha⟩⟩ := ha
    · exact (Bool.false_ne_true ha).elim
    · exact ha

end Places

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)] {n : ℕ}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι _)
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)

/-- **Images of the chains of pairs over a cover at their ends** are the chains of the bundles of
the pairs. -/
theorem exists_coverImages (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) :
    ∃ E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz),
      (∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (GlobalCut.start _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverFirst L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ) ∧
      ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (finish _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverSecond L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ := by
  obtain ⟨E₀⟩ := nonempty_baseImages_coverChains (hφ := hφ) (hz := hz) (d := d) (hd := hd)
    (hq := hq) (hb := hb) hG
  have ht (σ : Equiv.Perm (Fin (n + 1)))
      (x : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).obj) :=
    pointsOver_obj_of_permute (z := fun i : ULift.{u} (Fin (n + 1)) => z i.down)
      (s := ULift.map σ) (fun i => hz σ i.down) ((fiberProductFst φ (pairsToBase L)).obj x)
  have h := exists_pairImages (h := labelsAction n) (he₀ := Ends.isInitial) (he₁ := Ends.isTerminal)
    (hr := positionMap_labelsAction) (z := coverLabels L hq d hd) (hl := isStep_colourAction.{u} id)
    (hk := keepsStep_permuteStep) (m := coverMove L hq d hd hφ hz)
    (hm := fun σ τ => moveFirst_comp (hφ σ) (hφ τ) (hφ (σ * τ)) (hb σ τ)) hp (coverPoints hq d hd)
    ht E₀
  exact h

end SatakeTheory.MainEquivalence

end
