import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSlide
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Insertion
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValuePaths

/-!
# The join comparison at upright discs left of the marked interval

At upright discs above the real axis and left of all places right of the pattern, neither the push
nor the squeeze moves a position, and the framings keep pointing right. So there the deformation
does nothing to the value and the comparison is the appending.

## Main definitions

* `Canon.GluingPattern.IsLeftUpright`: such discs.

## Main results

* `Canon.GluingPattern.joinValueIso_app_of_isLeftUpright`.
-/

open CategoryTheory MonoidalCategory Function Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- Upright discs above the real axis and left of the marked disc and what is pushed. -/
structure IsLeftUpright (e : DiscEmbeddings P.orientation r) : Prop where
  /-- The discs are upright. -/
  upright : P.IsUpright e
  /-- They are left of what is pushed. -/
  re_le : ∀ i, (P.position (e.centres i)).re ≤ 4 * n
  /-- They are above the real axis. -/
  im_pos : ∀ i, 0 < (P.position (e.centres i)).im

variable {P}

/-- The positions of the centres with the marked one put first. -/
theorem IsLeftUpright.joinShadow_point {e : DiscEmbeddings P.orientation r} (he : P.IsLeftUpright e)
    (t : I) (i : Fin (r + 1)) :
    P.position (((P.joinShadow r).evalAt e t).point i) =
        P.position ((P.appendLast r (P.shadow r e)).point i) ∧
      0 < (((P.joinShadow r).evalAt e t).framing i).re := by
  have h0 : 0 < P.markedPoint.2.re := by
    obtain ⟨c, hc, e⟩ := P.exists_markedPoint_framing
    rwa [e, ofReal_re]
  have hpos : ∀ s i, P.position ((P.shadowPushed r (s, e)).point i) = P.position (e.centres i) :=
    fun s i => by rw [shadowPushed_point, position_push_of_le P s (he.re_le i)]
  have hfr : ∀ s i, 0 < ((P.shadowPushed r (s, e)).framing i).re := fun s i =>
    P.re_framing_pos (he.upright.pushStage s) i
  have hend : ∀ s, P.position ((P.shadow r e).point s) = P.position (e.centres s) := fun _ => rfl
  have happ : ∀ (c : P.PointFamily r), (∀ i, P.position (c.point i) = P.position (e.centres i)) →
      ∀ i : Fin r, P.position ((P.appendLast r c).point i.succ) = P.position (e.centres i) := by
    intro c hc i
    show P.position (P.squeezeBy (1, c.point i)) = _
    rw [P.squeezeBy_of_le 1 (by rw [hc]; linarith [he.re_le i]), hc]
  show P.position (((P.joinShadow r) (t, e)).point i) = _ ∧
    0 < (((P.joinShadow r) (t, e)).framing i).re
  rw [joinShadow, ContinuousMap.Homotopy.trans_apply]
  induction i using Fin.cases with
  | zero => split_ifs <;> exact ⟨rfl, h0⟩
  | succ i =>
    rw [happ _ hend i]
    split_ifs with ht
    · refine ⟨?_, hfr 1 i⟩
      show P.position (P.squeezeBy (_, (P.shadowPushed r (1, e)).point i)) = _
      rw [P.squeezeBy_of_le _ (by rw [hpos]; linarith [he.re_le i]), hpos]
    · exact ⟨happ _ (hpos _) i, hfr _ i⟩

/-- The deformation stays where nothing changes. -/
theorem IsLeftUpright.movesContinuously_joinShadow {e : DiscEmbeddings P.orientation r}
    (he : P.IsLeftUpright e) : MovesContinuously ((P.joinShadow r).evalAt e) univ := by
  refine ⟨fun i => ?_, fun i t _ => ?_⟩
  · simp only [(he.joinShadow_point _ i).1]
    exact continuousOn_const
  · exact ((continuousAt_arg (.inl (he.joinShadow_point t i).2)).comp
      (f := fun s => ((P.joinShadow r).evalAt e s).framing i)
      ((PointFamily.continuous_framing i).comp
        ((P.joinShadow r).evalAt e).continuous).continuousAt).continuousWithinAt

/-- The deformation keeps the order. -/
theorem IsLeftUpright.order_joinShadow {e : DiscEmbeddings P.orientation r}
    (he : P.IsLeftUpright e) (t : I) :
    P.order ((P.joinShadow r).evalAt e t) = P.order (P.appendLast r (P.shadow r e)) :=
  P.order_eq_order fun i j h => by
    simpa only [key, (he.joinShadow_point t i).1, (he.joinShadow_point t j).1] using h

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} (J : Fin n → (freeModule a ≅ freeModule a)) (hJ : P.JumpsExchange J)

/-- The marked disc is listed last. -/
theorem IsLeftUpright.keyList_shadow_join {e : DiscEmbeddings P.orientation r}
    (he : P.IsLeftUpright e) :
    keyList (P.key (P.shadow (r + 1) (P.markedPush.join r e))) =
      appendZero (keyList (P.key (P.shadow r e))) := by
  have h := he.order_joinShadow 0
  rw [show (P.joinShadow r).evalAt e 0 = P.shadow (r + 1) (P.markedPush.join r e) from
    ((P.joinShadow r).evalAt e).source] at h
  rw [keyList_key, h, ← keyList_key, keyList_key_appendLast]

/-- At such discs the comparison is appending. -/
theorem joinValueIso_app_of_isLeftUpright {e : DiscEmbeddings P.orientation r}
    (he : P.IsLeftUpright e) (c : A) (X : Fin r → A) :
    ((((joinValueIso r J hJ).app c).app ⟨e⟩).app X).hom =
      (appendObjIso a (he.keyList_shadow_join) c X).hom := by
  have hp := patternValue_map_of_continuous hJ ((P.joinShadow r).evalAt e)
    he.movesContinuously_joinShadow
    (fun t => (he.order_joinShadow t).trans ((he.order_joinShadow 0).symm.trans
      (congrArg P.order ((P.joinShadow r).evalAt e).source)))
    ((congrArg P.order ((P.joinShadow r).evalAt e).source.symm).trans (he.order_joinShadow 0))
  have cancel : ∀ {F G : (Fin (r + 1) → A) ⥤ (actionMonad a A).Algebra} {g : F ⟶ G} {g' : G ⟶ F}
      (h : F = G), g = eqToHom h → g ≫ g' = 𝟙 F → g' = eqToHom h.symm := by
    intro F G g g' h e e'
    subst e h
    simpa using e'
  have hi := cancel (g' := (patternValue J hJ (r + 1)).map ((P.joinShadowIso r).inv.app ⟨e⟩))
    _ hp ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (patternValue J hJ (r + 1)).map
        ((congrArg (· ≫ _) (P.joinShadowIso_app r e).symm).trans
          ((P.joinShadowIso r).hom_inv_id_app _))).trans ((patternValue J hJ (r + 1)).map_id _)))
  have key : ∀ {L₁ L₂ : List (Fin (r + 1))} (h₂ : L₂ = appendZero (keyList (P.key (P.shadow r e))))
      (h₁ : L₁ = L₂) (h : value a L₂ = value a L₁) (m : value a L₂ ⟶ value a L₁),
      m = eqToHom h → (appendObjIso a h₂ c X).hom ≫ m.app (Fin.cons c X) =
        (appendObjIso a (h₁.trans h₂) c X).hom := by
    intro L₁ L₂ h₂ h₁ h m hm
    subst h₁ hm
    exact Category.comp_id _
  exact (joinValueIso_app r J hJ e c X).trans (key (P.keyList_key_appendLast _)
    ((he.keyList_shadow_join).trans (P.keyList_key_appendLast _).symm) _ _ hi)

end Canon.GluingPattern

end
