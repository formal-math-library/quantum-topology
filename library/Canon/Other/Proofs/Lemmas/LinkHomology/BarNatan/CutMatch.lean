import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.PlaceMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SquareCancellation

/-!
# States that open one small circle

Two states that open the same small circle match, so giving birth to it over one of them and
merging it at the crossing that opens the other, or splitting it off there and capping it, is
that match; and a square with the circle at one corner cancels. The isomorphisms of states
matched by maps of places compose as these maps do.
-/

namespace Canon

open BarNatan CategoryTheory Sum

namespace BarNatan

variable {n : ℕ} {S T U : Smoothing n}

theorem UndottedCob.relabelIso_trans {k : Type*} [CommRing k] (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (ε' : T.Circle ≃ U.Circle) (hm' : U.matching = T.matching) :
    UndottedCob.relabelIso ε hm ≪≫ UndottedCob.relabelIso ε' hm' =
      (UndottedCob.relabelIso (ε.trans ε') (hm'.trans hm) :
        (⟨S⟩ : UndottedCob k n) ≅ ⟨U⟩) :=
  Iso.ext ((UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel ε hm)
      (UndottedCob.isUndotted_relabel ε' hm')).trans
    (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel ε hm ε' hm'))))

end BarNatan

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {O : Type} [Fintype O] [LinearOrder O] {D D' D'' : UnorientedVirtualTangleDiagram b}
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings} {o'' : O ↪ Fin D''.numCrossings}
  {σ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)}
  {σ'' : Finset (Fin D''.numCrossings)} {f : D.Place → D'.Place} {g : D'.Place → D.Place}
  {f' : D'.Place → D''.Place} {g' : D''.Place → D'.Place} {f'' : D.Place → D''.Place}
  {g'' : D''.Place → D.Place} {k : Type*} [CommRing k]

namespace PlaceEquiv

/-- The isomorphisms of matched states compose as the maps of places do. -/
theorem iso₀_trans (h : PlaceEquiv o o' σ σ' f g) (h' : PlaceEquiv o' o'' σ' σ'' f' g')
    (h'' : PlaceEquiv o o'' σ σ'' f'' g'')
    (heq : ∀ x, D''.localSetoid o'' σ'' (f' (f x)) (f'' x))
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hD'' : D''.IsPlanar) (B : Finset O) :
    h.localMatch.iso₀ (k := k) hD hD' B ≪≫ h'.localMatch.iso₀ hD' hD'' B =
      h''.localMatch.iso₀ hD hD'' B := by
  refine (UndottedCob.relabelIso_trans _ _ _ _).trans ?_
  congr 1
  ext c
  rcases c with K | j
  · obtain ⟨x, hK, -⟩ := mem_circleSet_iff.1 K.2
    obtain ⟨K', e, hK'⟩ := h.circleEquiv_inl hD hD' B hK
    obtain ⟨K'', e', hK''⟩ := h'.circleEquiv_inl hD' hD'' B hK'
    obtain ⟨K₁, e₁, hK₁⟩ := h''.circleEquiv_inl hD hD'' B hK
    show Equiv.sumEmpty _ _ (h'.localMatch.circleEquiv hD' hD'' B
        (Equiv.sumEmpty _ _ (h.localMatch.circleEquiv hD hD' B (inl K)))) =
      Equiv.sumEmpty _ _ (h''.localMatch.circleEquiv hD hD'' B (inl K))
    rw [e, e₁]
    show Equiv.sumEmpty _ _ (h'.localMatch.circleEquiv hD' hD'' B (inl K')) = inl K₁
    rw [e']
    refine congrArg Sum.inl (Subtype.ext ?_)
    rw [hK'', hK₁]
    exact closure_eq_of_stateSetoid (localSetoid_le_stateSetoid B (heq x))
  · show Equiv.sumEmpty _ _ (h'.localMatch.circleEquiv hD' hD'' B
        (Equiv.sumEmpty _ _ (h.localMatch.circleEquiv hD hD' B (inr j)))) =
      Equiv.sumEmpty _ _ (h''.localMatch.circleEquiv hD hD'' B (inr j))
    rw [h.circleEquiv_inr, h''.circleEquiv_inr]
    show Equiv.sumEmpty _ _ (h'.localMatch.circleEquiv hD' hD'' B (inr _)) = _
    rw [h'.circleEquiv_inr]
    rfl

/-- The isomorphism of the reversed match is the inverse. -/
theorem iso₀_symm (h : PlaceEquiv o o' σ σ' f g) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B : Finset O) :
    h.symm.localMatch.iso₀ (k := k) hD' hD B = (h.localMatch.iso₀ hD hD' B).symm := by
  have h₁ : PlaceEquiv o o σ σ id id :=
    ⟨h.outer, h.outer, rfl, ⟨fun _ => rfl, fun x => .rel _ _ (.inl rfl),
      fun x => .rel _ _ (.inr rfl)⟩, ⟨fun _ => rfl, fun x => .rel _ _ (.inl rfl),
      fun x => .rel _ _ (.inr rfl)⟩, fun x => .refl _, fun x => .refl _⟩
  have e := iso₀_trans (k := k) h h.symm h₁ (fun x => .symm _ _ (h.left_inv x)) hD hD' hD B
  have e₁ := iso₀_trans (k := k) h₁ h₁ h₁ (fun x => .refl _) hD hD hD B
  have hid : h₁.localMatch.iso₀ (k := k) hD hD B = Iso.refl _ := by
    refine Iso.ext ?_
    rw [← cancel_mono (h₁.localMatch.iso₀ (k := k) hD hD B).hom]
    exact (congrArg Iso.hom e₁).trans (Category.id_comp _).symm
  rw [hid] at e
  refine Iso.ext ?_
  rw [Iso.symm_hom, ← cancel_epi (h.localMatch.iso₀ (k := k) hD hD' B).hom, Iso.hom_inv_id]
  exact congrArg Iso.hom e

end PlaceEquiv

namespace IsCut

variable {σ τ τ' : Finset (Fin D.numCrossings)} {x₀ : D.Place} {φ φ' : D.Place → D.Place}
  (h : IsCut o σ τ x₀ φ) (h' : IsCut o σ τ' x₀ φ')

include h h'

omit [LinearOrder O] in
/-- Two states that open one small circle have the same paths. -/
theorem placeEquiv (hτ : ∀ i, o i ∉ τ) (hτ' : ∀ i, o i ∉ τ') :
    PlaceEquiv o o τ' τ φ' φ where
  outer := hτ'
  outer' := hτ
  numFreeCircles_eq := rfl
  map := ⟨fun w => h'.fixed _ (h'.closed w), fun x => h.le (h'.rel (.rel _ _ (.inl rfl))),
    fun x => h.le (h'.rel (.rel _ _ (.inr rfl)))⟩
  inv := ⟨fun w => h.fixed _ (h.closed w), fun x => h'.le (h.rel (.rel _ _ (.inl rfl))),
    fun x => h'.le (h.rel (.rel _ _ (.inr rfl)))⟩
  left_inv x := by
    rw [h.fixed _ (h'.not_rel x)]
    exact h'.rel_self x
  right_inv x := by
    rw [h'.fixed _ (h.not_rel x)]
    exact h.rel_self x

/-- A crossing that opens the small circle is a merge as seen from either opened state. -/
theorem isMerge_other (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hτ' : ∀ i, o i ∉ τ')
    {c : Fin D.numCrossings} (hcov : σ ⋖ τ' ∧ τ' \ σ = {c} ∨ τ' ⋖ σ ∧ σ \ τ' = {c}) :
    LocalMatch.IsMerge (h.localMatch hσ hτ) (h.placeEquiv h' hτ hτ').localMatch c x₀ := by
  refine ⟨h'.le, ?_, (h'.isMerge hσ hτ' hcov).changed, fun z z' hz => ?_⟩
  · exact ⟨_, (Equiv.eq_symm_apply _).1
      (show _ = (h.localMatch hσ hτ).circles.symm (inr ()) from rfl),
      (D.mem_localClass_iff o σ).2 (.refl _)⟩
  · obtain rfl : z = h.circleMap (inl z') := by
      rw [← h.localMatch_circles_symm hσ hτ, ← hz, Equiv.symm_apply_apply]
    rcases z' with K | j
    · refine .inl ?_
      obtain ⟨y, hK, -⟩ := mem_localCircleSet.1 K.2
      show K.1 \ closureUnder D.edge (D.localPartner o σ) x₀ ⊆
        ((h.placeEquiv h' hτ hτ').symm.circleSetMap K).1
      rw [(h.placeEquiv h' hτ hτ').symm.circleSetMap_eq
        (show y ∈ K.1 from hK ▸ (D.mem_localClass_iff o τ).2 (.refl _)), hK, h.sdiff_eq]
      intro z
      simp only [mem_localClass_iff]
      exact fun hz => h'.le hz
    · exact .inr rfl

variable (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hτ' : ∀ i, o i ∉ τ') (hD : D.IsPlanar)
  {B : Finset O}

/-- A born small circle merged at another crossing is the match of the two opened states. -/
theorem cup_comp_stateSaddle {c : Fin D.numCrossings} (hd : τ' \ σ = {c}) (hcov : σ ⋖ τ')
    (hB : D.joinState o σ B ⋖ D.joinState o τ' B) :
    (UndottedCob.cup k (stateSmoothing hD (D.joinState o τ B)) ≫
        ((h.localMatch hσ hτ).iso hD hD B).inv) ≫
        UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) =
      ((h.placeEquiv h' hτ hτ').localMatch.iso₀ (k := k) hD hD B).inv := by
  let R := (h.localMatch hσ hτ).iso (k := k) hD hD B
  let N := (h.placeEquiv h' hτ hτ').localMatch.iso₀ (k := k) hD hD B
  let x := (h.placeEquiv h' hτ hτ').localMatch.curveAt hD hD B x₀
  have key : UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) ≫ N.hom =
      R.hom ≫ UndottedCob.merge k _ x :=
    (UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)).trans
      ((Subtype.ext (congrArg (localClass _)
        ((h.isMerge_other h' hσ hτ hτ' (.inl ⟨hcov, hd⟩)).relabel_comp_mergeAt
          hD hD _ _ hd hB).symm)).trans
        (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _) _).symm)
  have gen : ∀ {A X Y Z : UndottedCob k b} (i : A ⟶ X) (R : Y ≅ X) (E : Y ⟶ Z) (N : Z ≅ A)
      (m : X ⟶ A), E ≫ N.hom = R.hom ≫ m → i ≫ m = 𝟙 A → (i ≫ R.inv) ≫ E = N.inv := by
    intro A X Y Z i R E N m hE hi
    rw [← cancel_mono N.hom]
    simp [hE, hi]
  exact gen _ R _ N _ key (UndottedCob.cupOn_mergeAt _ _)

/-- A small circle split off at another crossing and capped is the match of the two opened
states. -/
theorem stateSaddle_comp_cap {c : Fin D.numCrossings} (hd : σ \ τ' = {c}) (hcov : τ' ⋖ σ)
    (hB : D.joinState o τ' B ⋖ D.joinState o σ B) :
    UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) ≫
        ((h.localMatch hσ hτ).iso hD hD B).hom ≫ UndottedCob.cap k _ =
      ((h.placeEquiv h' hτ hτ').localMatch.iso₀ (k := k) hD hD B).hom := by
  let R := (h.localMatch hσ hτ).iso (k := k) hD hD B
  let N := (h.placeEquiv h' hτ hτ').localMatch.iso₀ (k := k) hD hD B
  let x := (h.placeEquiv h' hτ hτ').localMatch.curveAt hD hD B x₀
  have key : UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) ≫ R.hom =
      N.hom ≫ UndottedCob.split k _ x :=
    (UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)).trans
      ((Subtype.ext (congrArg (localClass _)
        ((h.isMerge_other h' hσ hτ hτ' (.inr ⟨hcov, hd⟩)).relabel_comp_splitAt
          hD hD _ _ hd hB).symm)).trans
        (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _) _).symm)
  have gen : ∀ {A X Y Z : UndottedCob k b} (E : Z ⟶ Y) (R : Y ≅ X) (N : Z ≅ A) (s : A ⟶ X)
      (p : X ⟶ A), E ≫ R.hom = N.hom ≫ s → s ≫ p = 𝟙 A → E ≫ R.hom ≫ p = N.hom := by
    intro A X Y Z E R N s p hE hs
    rw [reassoc_of% hE, hs, Category.comp_id]
  exact gen _ R N _ _ key (UndottedCob.splitAt_capOff _ _)

end IsCut

section Square

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {k : Type*} [CommRing k] {hD : D.IsPlanar}
  {β : Finset (Fin D.numCrossings)} {c d : Fin D.numCrossings} {x₀ : D.Place}
  {φ φ' : D.Place → D.Place}

omit [LinearOrder O] in
theorem IsCut.circles_symm_inr {σ τ τ' : Finset (Fin D.numCrossings)} (h : IsCut o σ τ x₀ φ)
    (h' : IsCut o σ τ' x₀ φ') (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) (hτ' : ∀ i, o i ∉ τ') :
    (h.localMatch hσ hτ).circles.symm (.inr ()) =
      (h'.localMatch hσ hτ').circles.symm (.inr ()) := by
  rw [h.localMatch_circles_symm, h'.localMatch_circles_symm]
  simp only [IsCut.circleMap, Sum.elim_inr]

/-- A square at whose one corner two cuts open one circle retracts onto the opposite corner. -/
theorem exists_retraction_of_isCut {γ : Bool × Bool → Finset (Fin D.numCrossings)}
    (hγ : γ = squareState β c d) (hne : c ≠ d) (hc : c ∉ β) (hd : d ∉ β)
    (hout : ∀ a i, o i ∉ γ a) (hoc : ∀ i, o i ≠ c) (hod : ∀ i, o i ≠ d)
    (h₀ : IsCut o (γ (false, true)) (γ (false, false)) x₀ φ)
    (h₁ : IsCut o (γ (false, true)) (γ (true, true)) x₀ φ')
    (V : Limits.Bicone fun a => blockStates o k hD (γ a)) (dd : V.pt ⟶ V.pt)
    (ht : ∑ a, V.π a ≫ V.ι a = 𝟙 V.pt) (hdd : dd ≫ dd = 0)
    (hentry : ∀ a a', V.entry dd a a' = blockEntry o k hD (γ a) (γ a')) :
    ∃ T : DeformationRetraction dd (blockEntry o k hD (γ (true, false)) (γ (true, false))),
      T.f = V.π (true, false) - V.π (false, true) ≫
          (h₀.localMatch (hout _) (hout _)).capBlock k hD
              ((γ (false, false)).filter fun l => l < c).card ≫
            blockEntry o k hD (γ (false, false)) (γ (true, false)) ∧
      T.g = V.ι (true, false) - blockEntry o k hD (γ (true, false)) (γ (true, true)) ≫
          (h₁.localMatch (hout _) (hout _)).cupBlock k hD
              ((γ (false, true)).filter fun l => l < d).card ≫ V.ι (false, true) ∧
      T.h = V.π (false, true) ≫ (h₀.localMatch (hout _) (hout _)).capBlock k hD
              ((γ (false, false)).filter fun l => l < c).card ≫ V.ι (false, false) +
          V.π (true, true) ≫ (h₁.localMatch (hout _) (hout _)).cupBlock k hD
              ((γ (false, true)).filter fun l => l < d).card ≫ V.ι (false, true) := by
  subst hγ
  refine IsCircleSquare.exists_retraction (M₀ := h₀.localMatch _ _) (M₁ := h₁.localMatch _ _)
    (x := x₀) ⟨hoc, hod, hne, hc, hd, ?_, fun B h => ?_, fun B h => ?_⟩ V dd ht hdd hentry
  · exact h₀.circles_symm_inr h₁ (hout _) (hout _) (hout _)
  · exact h₀.stateSaddle_comp_relabel hD (hout _) (hout _) (Finset.covBy_insert hc) h
  · have hd' : d ∉ insert c β := by simp [hne.symm, hd]
    exact h₁.stateSaddle_eq_mergeAt hD (hout _) (hout _) (Finset.covBy_insert hd') h

end Square

end UnorientedVirtualTangleDiagram

end Canon
