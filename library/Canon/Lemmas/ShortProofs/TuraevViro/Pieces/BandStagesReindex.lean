/-
Bands between surfaces whose discs are renamed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStages
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReindex

/-!
# Bands and renamed discs

A band between two surfaces closed by discs is one between their closures that name the discs
differently, with the same darts and triangles.

## Main results

* `TuraevViro.Excision.nonempty_discClosure_rename`: the closure with renamed discs.
* `TuraevViro.Excision.IsBandClosure.rename`: the band with renamed discs.
* `TuraevViro.Excision.StageBand.nonempty_rename`: so for bands between stages.
-/

noncomputable section

open PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended.Pieces

namespace TuraevViro.Excision

variable {n₀ n : ℕ} {ι₀ ι₀' ι ι' : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {v₀' : ι₀' → Fin n₀}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {v' : ι' → Fin n}

/-- **A closure with renamed discs.** -/
theorem nonempty_discClosure_rename {K' : PreAbstractSimplicialComplex (Fin n)}
    {P' : Set (Fin 3 → Fin n)} (S : DiscClosure K P v) (hK : K' = K) (hP : P' = P) (e : ι ≃ ι')
    (hv : ∀ a, v' (e a) = v a) : Nonempty (DiscClosure K' P' v') := by
  classical
  subst hK hP
  have hface : ∀ d x, Sum.map id e (S.face d) = Sum.inr x → S.face d = Sum.inr (e.symm x) := by
    intro d x hd
    rcases h : S.face d with t | y <;> rw [h] at hd <;>
      simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inr.injEq] at hd
    rw [← hd, e.symm_apply_apply]
  exact ⟨{
    rot := S.rot
    face := Sum.map id e ∘ S.face
    discBase := S.discBase ∘ e.symm
    vert_surjective := S.vert_surjective
    card_le_three := S.card_le_three
    vert_eq_iff := S.vert_eq_iff
    face_eq_iff := fun d d' => ⟨fun h => (S.face_eq_iff d d').1
        ((Function.Injective.sumMap Function.injective_id e.injective) h),
      fun h => congrArg (Sum.map id e) ((S.face_eq_iff d d').2 h)⟩
    face_side := fun t => congrArg (Sum.map id e) (S.face_side t)
    next_side := S.next_side
    face_discBase := fun a => by simp [S.face_discBase]
    vert_discBase := fun a => by
      obtain ⟨a, rfl⟩ := e.surjective a
      simp [S.vert_discBase, hv]
    disc_vertex_inj := fun d d' x x' h h' =>
      S.disc_vertex_inj d d' _ _ (hface d x h) (hface d' x' h')
    disc_opposite := fun d x h => by
      obtain ⟨t, ht⟩ := S.disc_opposite d _ (hface d x h)
      exact ⟨t, congrArg (Sum.map id e) ht⟩ }⟩

/-- Two closures of one surface have the same walks. -/
theorem walk_eq_of_marked_eq (S : DiscClosure K P v) (S' : DiscClosure K P v') (e : ι ≃ ι')
    (hv : ∀ a, v' (e a) = v a) :
    (∀ d, walk S'.toMap d = walk S.toMap d) ∧ ∀ a, S'.discBase (e a) = S.discBase a := by
  have h := IsRelabelling.of_marked_eq S S' rfl rfl e hv
  have hrot : S'.rot = S.rot := Equiv.ext fun d => Subtype.ext (h.rot d d rfl)
  exact ⟨fun d => by simp only [walk, DiscClosure.toMap, hrot],
    fun a => Subtype.ext (h.discBase a)⟩

variable {α J : Type} {word : J → List α} {L : List α} {Pl : MergePlan word L}
  {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}

/-- **A band with renamed discs.** -/
theorem IsBandClosure.rename {a b : ι₀} {i : Fin n₀ → Fin n} {jD : ι → ι₀} {emb : α → K.Dart}
    {tri : J → K.OrdTriangle} {c : K.Dart} (h : IsBandClosure Pl U T a b i jD emb tri c)
    (U' : DiscClosure K₀ P₀ v₀') (T' : DiscClosure K P v') (e₀ : ι₀ ≃ ι₀') (e : ι ≃ ι')
    (hv₀ : ∀ x, v₀' (e₀ x) = v₀ x) (hv : ∀ x, v' (e x) = v x) :
    IsBandClosure Pl U' T' (e₀ a) (e₀ b) i (e₀ ∘ jD ∘ e.symm) emb tri c := by
  obtain ⟨hw₀, hb₀⟩ := walk_eq_of_marked_eq U U' e₀ hv₀
  obtain ⟨hw, hb⟩ := walk_eq_of_marked_eq T T' e hv
  have hside₀ : ∀ x, walk U'.toMap (U'.base.1 (Sum.inr (e₀ x))) =
      walk U.toMap (U.base.1 (Sum.inr x)) := fun x => by
    show walk U'.toMap (U'.discBase (e₀ x)) = walk U.toMap (U.discBase x)
    rw [hw₀, hb₀]
  exact {
    strictMono := h.strictMono
    image_mem := h.image_mem
    orientation := h.orientation
    ne := e₀.injective.ne h.ne
    disc_injective := e₀.injective.comp (h.disc_injective.comp e.symm.injective)
    exists_disc := fun j₀ h₁ h₂ => by
      obtain ⟨x, rfl⟩ := e₀.surjective j₀
      obtain ⟨j, hj⟩ := h.exists_disc x (ne_of_apply_ne e₀ h₁) (ne_of_apply_ne e₀ h₂)
      exact ⟨e j, by simp [hj]⟩
    disc_ne := fun j => ⟨e₀.injective.ne (h.disc_ne _).1, e₀.injective.ne (h.disc_ne _).2⟩
    disc_sides := fun j => by
      obtain ⟨x, rfl⟩ := e.surjective j
      show (walk T'.toMap (T'.discBase (e x))).map (·.1) = _
      rw [hw, hb, Function.comp_apply, Function.comp_apply, e.symm_apply_apply, hside₀]
      exact h.disc_sides x
    band := ⟨fun x y hxy => h.band.cell_injective
        (congrArg Sum.inl (Sum.inl_injective hxy)), h.band.nodup,
      fun j => (h.band.walk_eq j).trans (hw _).symm, h.band.flip_eq, h.band.vert_ne⟩
    triangle_cases := h.triangle_cases
    triangle_ne := h.triangle_ne
    merged_sides := by
      rw [hside₀, hside₀]
      exact h.merged_sides
    cut_lt := h.cut_lt }

/-- **A band between stages with renamed discs.** -/
theorem StageBand.nonempty_rename {m : ℕ} {κ κ₁ κ₂ κ₁' κ₂' : Type}
    {K₁ K₁' K₂ K₂' : PreAbstractSimplicialComplex (Fin m)}
    {P₁ P₁' P₂ P₂' : Set (Fin 3 → Fin m)} {v₁ : κ₁ → Fin m} {v₂ : κ₂ → Fin m}
    {v₁' : κ₁' → Fin m} {v₂' : κ₂' → Fin m} {U : DiscClosure K₁ P₁ v₁}
    {T : DiscClosure K₂ P₂ v₂} {dU : κ₁ → κ} {dT : κ₂ → κ} {l r : κ}
    {side : α → Fin m × Fin m} {cut : Fin m × Fin m}
    (A : StageBand Pl U T dU dT l r side cut) (U' : DiscClosure K₁' P₁' v₁')
    (T' : DiscClosure K₂' P₂' v₂') (e₁ : κ₁ ≃ κ₁') (e₂ : κ₂ ≃ κ₂') (hK₁ : K₁' = K₁)
    (hP₁ : P₁' = P₁) (hK₂ : K₂' = K₂) (hP₂ : P₂' = P₂) (hv₁ : ∀ x, v₁' (e₁ x) = v₁ x)
    (hv₂ : ∀ x, v₂' (e₂ x) = v₂ x) {κ' : Type} (p : κ → κ') {dU' : κ₁' → κ'} {dT' : κ₂' → κ'}
    {l' r' : κ'} (hdU : dU' ∘ e₁ = p ∘ dU) (hdT : dT' ∘ e₂ = p ∘ dT) (hl : p l = l')
    (hr : p r = r') : Nonempty (StageBand Pl U' T' dU' dT' l' r' side cut) := by
  subst hK₁ hP₁ hK₂ hP₂ hl hr
  refine ⟨⟨e₁ A.fst, e₁ A.snd, e₁ ∘ A.keepDisc ∘ e₂.symm, A.emb, A.tri, A.cutDart,
    A.isBandClosure.rename U' T' e₁ e₂ hv₁ hv₂, (congrFun hdU _).trans (congrArg p A.disc_fst),
    (congrFun hdU _).trans (congrArg p A.disc_snd), ?_, A.side_eq, A.cut_eq⟩⟩
  funext x
  obtain ⟨x, rfl⟩ := e₂.surjective x
  simpa using (congrFun hdU _).trans ((congrArg p (congrFun A.disc_comp x)).trans
    (congrFun hdT x).symm)

end TuraevViro.Excision

end
