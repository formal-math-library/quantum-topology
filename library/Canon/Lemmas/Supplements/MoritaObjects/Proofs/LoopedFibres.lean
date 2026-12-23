import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.HigherCat.Proofs.LoopingFibre
import Canon.Lemmas.HigherCat.Proofs.UnitEndomorphisms
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTransport
import Canon.Lemmas.Supplements.MoritaObjects.LiftedIsomorphisms
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.CompletedFibres
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.LiftedFactorizations
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.LoopedLifts

/-!
# Double loopings of homotopy fibres and completions

Let composites of 3-morphisms lift along a map of 3-fold Segal spaces that is an equivalence on
objects, 1-morphisms and 2-morphisms.  Then the invertible 3-morphisms from an iterated identity
lift.  So the double loopings of the homotopy fibres of this map have those of its completion as
completions.

## Main results

* `Supplements.exists_iso_iteratedLooping`
* `Supplements.isDwyerKanEquivalence_iteratedLoopingMap_of_isHomotopyPullback`
* `Supplements.isDwyerKanEquivalence_iteratedLoopingMap_map`
-/

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion
open FurtherTheory.FusionLoops.HigherCat (hoPullbackFunctor.snd)
open HigherFusion.UnitTransport (iteratedLoopingMap_square)

noncomputable section

namespace Supplements

/-- **Isomorphisms lift to the double looping.**  Let composites in the last direction lift along
`p : X ⟶ Y`, and let `X` and `Y` agree where an index is zero.  Then the isomorphisms of the double
looping of `Y` out of the unit lift to that of `X`. -/
theorem exists_iso_iteratedLooping {X Y : NUpleSimplicialSpace.{u} 3} {p : X ⟶ Y}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (p.app (op K)))
    (h : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p.naturality lastComposite))))
    {x : X.Obj} {y : Y.Obj} (hy : objMap p x = y) {b : (iteratedLooping (n := 1) 2 X x).Obj}
    (hb : b = iteratedLooping.base (n := 1) 2 X x) (z : hoCat (iteratedLooping (n := 1) 2 X x))
    (i : (hoCat.map (iteratedLoopingMap (n := 1) 2 p hy)).obj (hoCat.mk b) ≅
      (hoCat.map (iteratedLoopingMap (n := 1) 2 p hy)).obj z) :
    ∃ j : hoCat.mk b ≅ z, (hoCat.map (iteratedLoopingMap (n := 1) 2 p hy)).mapIso j = i := by
  subst hb
  exact exists_iso_of_factorizations _ (exists_factorization
    (IsNFoldSegal.iteratedLooping (n := 1) 2 hX x) (IsNFoldSegal.iteratedLooping (n := 1) 2 hY y)
    (isWeakEquivalence_iteratedLooping_zero hX.kanComplex_level hY.kanComplex_level h₀ hy)
    (surjective_lift_iteratedLooping hX.kanComplex_level hY.kanComplex_level h₀ h hy))
    (comp_comm_iteratedLooping_base 1 hX x) i

section Squares

variable {F T B S F' T' B' S' : NUpleSimplicialSpace.{u} 3} {i : F ⟶ T} {j : F ⟶ B} {q : T ⟶ S}
  {s : B ⟶ S} {i' : F' ⟶ T'} {j' : F' ⟶ B'} {q' : T' ⟶ S'} {s' : B' ⟶ S'} {f : F ⟶ F'} {t : T ⟶ T'}
  {b : B ⟶ B'} {c : S ⟶ S'} {x : F.Obj} {y : T.Obj} {z : B.Obj} {v : S.Obj} {x' : F'.Obj}
  {y' : T'.Obj} {z' : B'.Obj} {v' : S'.Obj}

/-- The double looping of a homotopy fibre of a completion is a Dwyer–Kan equivalence if composites
lift. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_of_isHomotopyPullback (hi : f ≫ i' = i ≫ t)
    (hj : f ≫ j' = j ≫ b) (hq : q ≫ c = t ≫ q') (hs : s ≫ c = b ≫ s') (ex : objMap i x = y)
    (ez : objMap j x = z) (ey : objMap q y = v) (es : objMap s z = v) (ex' : objMap i' x' = y')
    (ez' : objMap j' x' = z') (ey' : objMap q' y' = v') (es' : objMap s' z' = v')
    (ef : objMap f x = x') (et : objMap t y = y') (eb : objMap b z = z') (ec : objMap c v = v')
    (sq : ∀ K, IsHomotopyPullback ((iteratedLoopingMap (n := 1) 2 i ex).app K)
      ((iteratedLoopingMap (n := 1) 2 j ez).app K) ((iteratedLoopingMap (n := 1) 2 q ey).app K)
      ((iteratedLoopingMap (n := 1) 2 s es).app K))
    (sq' : ∀ K, IsHomotopyPullback ((iteratedLoopingMap (n := 1) 2 i' ex').app K)
      ((iteratedLoopingMap (n := 1) 2 j' ez').app K) ((iteratedLoopingMap (n := 1) 2 q' ey').app K)
      ((iteratedLoopingMap (n := 1) 2 s' es').app K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kB' : ∀ K, SSet.KanComplex (B'.obj K))
    (hB : ∀ K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 B z).obj K)))
    (hB' : ∀ K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 B' z').obj K)))
    (hF : IsNFoldSegal F) (hF' : IsCompleteNFoldSegal (iteratedLooping (n := 1) 2 F' x'))
    (ht : IsCompletion t) (hc : IsCompletion c)
    (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (q.app (op K)))
    (h₁ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (q.naturality lastComposite)))) :
    IsDwyerKanEquivalence (iteratedLoopingMap (n := 1) 2 f ef) :=
  isDwyerKanEquivalence_of_isHomotopyPullback sq sq' hB hB' (kanComplex_iteratedLooping_obj 2 kB z)
    (kanComplex_iteratedLooping_obj 2 kB' z') (IsNFoldSegal.iteratedLooping (n := 1) 2 hF x) hF'
    (iteratedLoopingMap_square 2 hi ef ex' ex et) (iteratedLoopingMap_square 2 hj ef ez' ez eb)
    (iteratedLoopingMap_square 2 hq ey ec et ey') (iteratedLoopingMap_square 2 hs es ec eb es')
    (ht.iteratedLoopingMap 2 et) (hc.iteratedLoopingMap 2 ec) (iteratedLooping.base 2 _ x)
    (exists_iso_iteratedLooping ht.1 hc.1 h₀ h₁ ey (objMap_iteratedLoopingMap_base (n := 1) 2 i ex))

end Squares

section Gap

variable {n : ℕ} {X Y X' Y' : NUpleSimplicialSpace.{u} n} {p : X ⟶ Y} {p' : X' ⟶ Y'} {u : X ⟶ X'}
  {v : Y ⟶ Y'}

/-- Lifting cells along a map up to homotopy is invariant under levelwise weak equivalences. -/
theorem surjective_lift_of_isWeakEquivalence (w : p ≫ v = u ≫ p')
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (kX' : ∀ K, SSet.KanComplex (X'.obj K)) (kY' : ∀ K, SSet.KanComplex (Y'.obj K))
    (hu : ∀ K, IsWeakEquivalence (u.app K)) (hv : ∀ K, IsWeakEquivalence (v.app K))
    {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)
    (h : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p.naturality φ)))) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p'.naturality φ))) := by
  have := kX L; have := kY K; have := kY L; have := kX' L; have := kY' K; have := kY' L
  have w' (M) : p.app M ≫ v.app M = u.app M ≫ p'.app M := NatTrans.congr_app w M
  have e : hoPullback.lift (p.naturality φ) ≫ hoPullback.map (u.app L) (v.app K) (v.app L) (w' L)
      (v.naturality φ) = u.app K ≫ hoPullback.lift (p'.naturality φ) :=
    (hoPullback.lift_map _ _ _ _ _ _).trans ((hoPullback.lift_congr _ (u.naturality φ) (w' K)).trans
      (hoPullback.comp_lift _ _).symm)
  intro c
  obtain ⟨b, rfl⟩ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hu L) (hv K) (hv L)
    (w' L) (v.naturality φ)).bijective_mapπ₀.2 c
  obtain ⟨a, rfl⟩ := h b
  exact ⟨SSet.mapπ₀ (u.app K) a, by rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, e]⟩

end Gap

section Fibres

variable {A C S X A' C' S' X' B B' : NUpleSimplicialSpace.{u} 3} {α : A ⟶ C} {β : S ⟶ C}
  {α' : A' ⟶ C'} {β' : S' ⟶ C'} (f : X ⟶ hoPullbackFunctor α β) (f' : X' ⟶ hoPullbackFunctor α' β')
  (g : B ⟶ hoPullbackFunctor α β) (g' : B' ⟶ hoPullbackFunctor α' β')

/-- **The double looping of a homotopy fibre.**  The map goes to a homotopy pullback, and only one
of its corners has a double looping that is not weakly contractible. -/
theorem isDwyerKanEquivalence_iteratedLoopingMap_map {t : X ⟶ X'} {b : B ⟶ B'}
    {m : hoPullbackFunctor α β ⟶ hoPullbackFunctor α' β'} {c : S ⟶ S'} (hf : f ≫ m = t ≫ f')
    (hg : g ≫ m = b ≫ g')
    (hm : m ≫ hoPullbackFunctor.snd α' β' = hoPullbackFunctor.snd α β ≫ c)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kA' : ∀ K, SSet.KanComplex (A'.obj K))
    (kC' : ∀ K, SSet.KanComplex (C'.obj K)) (kB' : ∀ K, SSet.KanComplex (B'.obj K))
    (hA : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 A x).obj K)))
    (hC : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 C x).obj K)))
    (hA' : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 A' x).obj K)))
    (hC' : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 C' x).obj K)))
    (hB : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 B x).obj K)))
    (hB' : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 B' x).obj K)))
    (ht : IsCompletion t) (hc : IsCompletion c) (hF : IsNFoldSegal (hoPullbackFunctor f g))
    (hF' : ∀ x, IsCompleteNFoldSegal (iteratedLooping (n := 1) 2 (hoPullbackFunctor f' g') x))
    {q : X ⟶ S} (hq : f ≫ hoPullbackFunctor.snd α β = q)
    (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (q.app (op K)))
    (h₁ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (q.naturality lastComposite))))
    (x : NUpleSimplicialSpace.Obj (n := 1 + 2) (hoPullbackFunctor f g)) : IsDwyerKanEquivalence
      (iteratedLoopingMap (n := 1) 2 (hoPullbackFunctor.map t b m hf hg) (x := x) rfl) := by
  subst hq
  have kX := ht.1.kanComplex_level
  have kX' := ht.2.1.1.kanComplex_level
  have kS := hc.1.kanComplex_level
  have kS' := hc.2.1.1.kanComplex_level
  have kP (K) : SSet.KanComplex ((hoPullbackFunctor f (𝟙 (hoPullbackFunctor α β))).obj K) :=
    have := kA K; have := kC K; have := kS K; have := kX K
    have : SSet.KanComplex ((hoPullbackFunctor α β).obj K) := kanComplex_hoPullback _ _
    kanComplex_hoPullback _ _
  have kP' (K) : SSet.KanComplex ((hoPullbackFunctor f' (𝟙 (hoPullbackFunctor α' β'))).obj K) :=
    have := kA' K; have := kC' K; have := kS' K; have := kX' K
    have : SSet.KanComplex ((hoPullbackFunctor α' β').obj K) := kanComplex_hoPullback _ _
    kanComplex_hoPullback _ _
  -- the path fibrations of `f` and `f'`
  let t₁ : hoPullbackFunctor f (𝟙 _) ⟶ hoPullbackFunctor f' (𝟙 _) :=
    hoPullbackFunctor.map t m m hf (by simp)
  let u : X ⟶ hoPullbackFunctor f (𝟙 _) := hoPullbackFunctor.lift (a := 𝟙 X) (b := f) (by simp)
  let u' : X' ⟶ hoPullbackFunctor f' (𝟙 _) := hoPullbackFunctor.lift (a := 𝟙 X') (b := f') (by simp)
  have hu (K) : IsWeakEquivalence (u.app K) := isWeakEquivalence_hoPullback_lift_id (f.app K)
  have ht₁ : IsCompletion t₁ := ht.of_levelwise_square (a := u) (b := u')
    (comp_hoPullbackFunctor_lift _ _ hf _ (by simp) hf.symm) hu
    (fun K => isWeakEquivalence_hoPullback_lift_id (f'.app K)) kP kP'
  let r : hoPullbackFunctor f (𝟙 _) ⟶ S := hoPullbackFunctor.snd f (𝟙 _) ≫ hoPullbackFunctor.snd α β
  let r' : hoPullbackFunctor f' (𝟙 _) ⟶ S' :=
    hoPullbackFunctor.snd f' (𝟙 _) ≫ hoPullbackFunctor.snd α' β'
  have hr : r ≫ c = t₁ ≫ r' := by
    have e : t₁ ≫ hoPullbackFunctor.snd f' (𝟙 _) = hoPullbackFunctor.snd f (𝟙 _) ≫ m :=
      hoPullbackFunctor_map_comp_snd _ _
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _))))
  have w : toPathFibration f g ≫ hoPullbackFunctor.snd f (𝟙 _) = hoPullbackFunctor.snd f g ≫ g :=
    hoPullbackFunctor_map_comp_snd _ _
  have hi : hoPullbackFunctor.map t b m hf hg ≫ toPathFibration f' g' = toPathFibration f g ≫ t₁ :=
    hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ (by simp) hg.symm (by simp)
  have hj : hoPullbackFunctor.map t b m hf hg ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ b := hoPullbackFunctor_map_comp_snd _ _
  have hs : (g ≫ hoPullbackFunctor.snd α β) ≫ c = b ≫ g' ≫ hoPullbackFunctor.snd α' β' :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hm.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans (Category.assoc _ _ _))))
  -- the base points
  let y := objMap (toPathFibration f g) x
  let z := objMap (hoPullbackFunctor.snd f g) x
  have e₁ : objMap (g ≫ hoPullbackFunctor.snd α β) z = objMap r y :=
    (congrArg (fun t => objMap (hoPullbackFunctor.snd α β) (objMap t x)) w).symm
  have e₂ : objMap (toPathFibration f' g') (objMap (hoPullbackFunctor.map t b m hf hg) x) =
      objMap t₁ y := congrArg (fun t => objMap t x) hi
  have e₃ : objMap (hoPullbackFunctor.snd f' g') (objMap (hoPullbackFunctor.map t b m hf hg) x) =
      objMap b z := congrArg (fun t => objMap t x) hj
  have e₄ : objMap r' (objMap t₁ y) = objMap c (objMap r y) :=
    (congrArg (fun t => objMap t y) hr).symm
  have e₅ : objMap (g' ≫ hoPullbackFunctor.snd α' β') (objMap b z) = objMap c (objMap r y) :=
    (congrArg (fun t => objMap t z) hs).symm.trans (congrArg (objMap c) e₁)
  have sq := isHomotopyPullback_iteratedLoopingMap_toPathFibration (n := 1) 2 f g kX kB kA kC kS hA
    hC (x := x) (p := y) (b := z) (s := objMap r y) rfl rfl rfl e₁
  have sq' := isHomotopyPullback_iteratedLoopingMap_toPathFibration (n := 1) 2 f' g' kX' kB' kA' kC'
    kS' hA' hC' e₂ e₃ e₄ e₅
  have hv : (f ≫ hoPullbackFunctor.snd α β) ≫ 𝟙 S = u ≫ r := by
    have e : u ≫ hoPullbackFunctor.snd f (𝟙 _) = f := NatTrans.ext (funext fun K =>
      hoPullback.lift_snd
        (NatTrans.congr_app ((Category.id_comp f).trans (Category.comp_id f).symm) K))
    exact (Category.comp_id _).trans ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _))
  have h₀' (K : Fin 3 → SimplexCategory) (hK : ∃ i, K i = ⦋0⦌) : IsWeakEquivalence (r.app (op K)) :=
    (hu (op K)).of_comp_left ((congrArg IsWeakEquivalence (NatTrans.congr_app hv (op K))).mp
      ((congrArg IsWeakEquivalence (Category.comp_id _)).mpr (h₀ K hK)))
  exact isDwyerKanEquivalence_iteratedLoopingMap_of_isHomotopyPullback hi hj hr hs rfl rfl rfl e₁ e₂
    e₃ e₄ e₅ rfl rfl rfl rfl sq sq' kB kB' (hB z) (hB' _) hF (hF' _) ht₁ hc h₀'
    (surjective_lift_of_isWeakEquivalence hv kX kS kP kS hu (fun _ => isWeakEquivalence_id _) _ h₁)

end Fibres

end Supplements

end
