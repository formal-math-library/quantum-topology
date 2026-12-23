import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.CommutativeModules.InertPushforward

/-!
# Values of modules over inert maps

A coCartesian edge of modules over an inert map of pointed finite sets has coCartesian values at
the squares of semi-inert maps with this source and an inert target.

## Main results

* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The pairs with the same image are a fibre product. -/
theorem isPullback_matchedPairs {X K S : SSet.{u}} (f : X ⟶ S) (g : K ⟶ S) :
    IsPullback ((matchedPairs f g).ι ≫ fst X K) ((matchedPairs f g).ι ≫ snd X K) f g := by
  have h (s : Limits.PullbackCone f g) :
      Subcomplex.range (lift s.fst s.snd) ≤ matchedPairs f g := by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
  refine ⟨⟨SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.2⟩,
    ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift _ (h s)) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m h₁ h₂ ↦ ?_⟩⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, lift_fst]
  · rw [← Category.assoc, Subcomplex.lift_ι, lift_snd]
  · rw [← cancel_mono (matchedPairs f g).ι, Subcomplex.lift_ι]
    exact CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (h₁.trans (lift_fst _ _).symm))
      ((Category.assoc _ _ _).trans (h₂.trans (lift_snd _ _).symm))

namespace commutativeModulesOver

open SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The values, over inert targets, of an edge that comes from its start by precomposition with
an inert map are coCartesian edges. -/
theorem isCoCartesianEdge_app_of_toNerve {σ : ComposableArrows FinPtd.{u} 1}
    (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))))
    {w : CommutativeModuleSimplex q ⦋1⦌} {x : CommutativeModuleSimplex q ⦋0⦌}
    (hw : w.chain = SSet.yonedaEquiv.symm σ) (hx : x.chain = SSet.yonedaEquiv.symm (startChain σ))
    (h : w.toNerve hw = nerveMap (toStart σ hφ) ≫ x.toNerve hx)
    (p : (matchedPairs w.chain semiInertArrows.source : SSet.{u}) _⦋1⦌)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge q (w.map.app _ p) := by
  obtain ⟨z, hz, hv⟩ := w.exists_toNerve_eq hw p
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
  rw [← hz] at hp
  have hg := (x.isInertPreserving_toNerve hx).2 _ _ ((toStart σ hφ).map g) rfl hp
  refine (congrArg (IsCoCartesianEdge q) (hv.trans ?_)).mpr hg
  rw [h]
  exact congrArg ((x.toNerve hx).app (op ⦋1⦌)) (nerveMap_app_mk₁ (toStart σ hφ) g)

/-- **Values of coCartesian edges.** A coCartesian edge of modules over an inert map has a
coCartesian value at every square of semi-inert maps with this source and an inert target. -/
theorem isCoCartesianEdge_value [InnerFibration q]
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    {e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (proj q A) e)
    (hi : NFin.IsInertEdge ((proj q A).app _ e)) {s : semiInertArrows.{u} _⦋1⦌}
    (hs : (commutativeModules.toFinPointed q).app _ e.1 = semiInertArrows.source.app _ s)
    (ht : NFin.IsInertEdge (semiInertArrows.target.app _ s)) :
    IsCoCartesianEdge q (commutativeModules.value e.1 s hs) := by
  let σ : ComposableArrows FinPtd.{u} 1 := (proj q A).app _ e
  have hx : CommutativeModuleSimplex.chain ((commutativeModulesOver q A : SSet.{u}).δ 1 e).1 =
      SSet.yonedaEquiv.symm (startChain σ) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((δ_naturality_apply (proj q A) 1 e).trans (ComposableArrows.ext₀ rfl)))
  obtain ⟨w, hw, hws, hwc, hwn⟩ :=
    commutativeModules.exists_coCartesian_edge_of_isInert σ hi _ hx
  have hwσ : (proj q A).app _ w = (proj q A).app _ e :=
    (congrArg SSet.yonedaEquiv hw).trans (Equiv.apply_symm_apply _ _)
  have hp : InnerFibration (proj q A) := ⟨MorphismProperty.of_isPullback (isPullback_proj q A)
    (commutativeModules.innerFibration_proj q).mem⟩
  let P := matchedPairs (proj q A) semiInertArrows.source
  have sq : IsPullback (P.ι ≫ fst _ _) (P.ι ≫ snd _ _) (proj q A) semiInertArrows.source :=
    isPullback_matchedPairs _ _
  have hP : InnerFibration (P.ι ≫ snd _ _) := ⟨MorphismProperty.of_isPullback sq hp.mem⟩
  have : Quasicategory semiInertArrows.{u} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.SemiInertArrow.{u}))
  let F : (P : SSet.{u}) ⟶ C := commutativeModules.valueMap q
    (P.ι ≫ fst _ _ ≫ (commutativeModulesOver q A).ι) (P.ι ≫ snd _ _) sq.w
  let e' : (P : SSet.{u}) _⦋1⦌ := ⟨(e, s), hs⟩
  let w' : (P : SSet.{u}) _⦋1⦌ := ⟨(w, s), hwσ.trans hs⟩
  refine IsCoCartesianEdge.app_of_same_source (e := e') (w := w') hP ‹_› F
    (.of_isPullback sq he) (.of_isPullback sq hwc) ?_ rfl ?_
  · exact Subtype.ext (Prod.ext hws.symm rfl)
  · exact isCoCartesianEdge_app_of_toNerve hi hw hx hwn _ ht

end commutativeModulesOver

end InfinityCat

end
