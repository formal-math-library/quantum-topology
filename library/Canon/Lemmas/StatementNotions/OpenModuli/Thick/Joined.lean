/-
Smoothly isomorphic surfaces with filling systems are joined by families over intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlagSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothTheory

/-!
# Surfaces joined by families over intervals

Two oriented surfaces with filling systems belong to one component of the moduli space if a smooth
isomorphism carries the orientation and the filling systems, and every component contains thick
surfaces.

## Main results

* `StatementNotions.OpenModuli.joined_of_isSmoothIso`
* `StatementNotions.OpenModuli.exists_joined_isThick`
-/

open CategoryTheory Simplicial ChainFactorization Set Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u}

namespace SurfaceFamily

variable {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β 0}
  {φ : ExtendedSimplex 0 → X.carrier → Y.carrier}

variable (X) in
/-- The constant family of complex structures gives the surface back. -/
theorem isIso_family_default : IsIso (family (default : X.Structures 0)) X fun _ x => x := by
  have h := IsIso.refl X
  refine ⟨⟨.refl _, fun b => ?_, fun b => ?_⟩, fun _ => surjective_id, fun b => ?_,
    fun i b => ?_, fun j b => ?_⟩ <;> obtain rfl := Subsingleton.elim default b
  · exact h.isSmoothEmbedding.oriented default
  · exact h.isSmoothEmbedding.label default
  · exact h.holomorphic default
  · exact h.incoming i default
  · exact h.outgoing j default

/-- The vertex `0` of an interval. -/
theorem simplexMap_succAbove_one (b : ExtendedSimplex 0) :
    (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b).1 1 = 0 := by
  simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]

/-- The vertex `1` of an interval. -/
theorem simplexMap_succAbove_zero (b : ExtendedSimplex 0) :
    (ExtendedSimplex.map (Fin.succAbove (0 : Fin 2)) b).1 0 = 0 ∧
      (ExtendedSimplex.map (Fin.succAbove (0 : Fin 2)) b).1 1 = 1 := by
  rw [Subsingleton.elim b ⟨fun _ => 1, by simp⟩]
  simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
  exact ⟨by simp, by simp; rfl⟩

/-- Smoothly isomorphic surfaces are the ends of a family over an interval. -/
theorem IsSmoothIso.exists_structures (h : IsSmoothIso X Y φ) : ∃ J : X.Structures 1,
    IsIso X ((family J).comap (Fin.succAbove 1)) (fun _ x => x) ∧
      IsIso ((family J).comap (Fin.succAbove 0)) Y φ := by
  have h' := (isIso_family_default X).isSmoothIso.trans h
  let F : ExtendedSimplex 1 → ∀ x : X.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x :=
    fun b => if b.1 1 = 0 then X.J default else (pullStructures h').1 default
  have e0 : (fun b => F (ExtendedSimplex.map (Fin.succAbove 1) b)) = (default : X.Structures 0).1 :=
    funext fun b => if_pos (simplexMap_succAbove_one b)
  have e1 : (fun b => F (ExtendedSimplex.map (Fin.succAbove 0) b)) = (pullStructures h').1 :=
    funext fun b => (if_neg ((simplexMap_succAbove_zero b).2.trans_ne one_ne_zero)).trans
      (congrArg _ (Subsingleton.elim _ _))
  obtain ⟨J, hJ, hJ'⟩ := exists_isRelComplexFamily (l := 0) (J := F) (K := X.collars)
    (default : X.Structures 0).2.isComplexFamily fun j => by
      fin_cases j
      · exact e1 ▸ (pullStructures h').2
      · exact e0 ▸ (default : X.Structures 0).2
  let K : X.Structures 1 := ⟨J, hJ⟩
  have h0 : K.comap (Fin.succAbove 1) = default := Subtype.ext
    ((funext fun b => hJ' 1 _ (simplexMap_succAbove_one b)).trans e0)
  have h1 : K.comap (Fin.succAbove 0) = pullStructures h' := Subtype.ext
    ((funext fun b => hJ' 0 _ (simplexMap_succAbove_zero b).1).trans e1)
  refine ⟨K, ?_, ?_⟩
  · exact (h0 ▸ (isIso_family_default X).symm fun _ _ => rfl :
      IsIso X (family (K.comap (Fin.succAbove 1))) _)
  · exact (h1 ▸ isIso_pullStructures h' : IsIso (family (K.comap (Fin.succAbove 0))) Y _)

end SurfaceFamily

variable {T : OrientationTheory L} {α β : OpenBoundary L} {P : Type} [Preorder P]

open SurfaceFamily

/-- **Surfaces with filling systems** belong to one component if a smooth isomorphism carries the
orientation and the filling systems. -/
theorem joined_of_isSmoothIso (hT : T.IsSmooth) {x y : FlaggedFamily T α.1 β.1 0 P}
    {φ : ExtendedSimplex 0 → x.surface.carrier → y.surface.carrier}
    (h : IsSmoothIso x.surface y.surface φ) (ho : T.Carries φ x.orientation y.orientation)
    (hf : ∀ k, y.flag k = h.isEmbeddingFamily.arcs '' x.flag k) :
    (flagSystem T).joined α β (.of P) x y := by
  obtain ⟨J, h1, h0⟩ := h.exists_structures
  let σ : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  have hσ : IsSmoothIso (x.surface.comap σ) (family J) fun _ x => x :=
    (((isIso_family_default x.surface).symm fun _ _ => rfl).isSmoothIso.comap σ).trans
      (isSmoothIso_family (Structures.comap σ default) J)
  obtain ⟨c, hc⟩ := hT.exists_carries hσ (T.comap σ x.orientation)
  let H : FlaggedFamily T α.1 β.1 1 P :=
    { surface := family J
      orientation := c
      flag := x.flag
      isFilling_flag := fun k => by
        have h := hσ.isFilling ((x.isFilling_flag k).comap σ)
        have e := (IsEmbeddingFamily.refl (n := 1) x.surface.carrier).image_arcs_eq_self
          (fun _ _ => rfl) (x.flag k)
        exact e ▸ h
      monotone_flag := x.monotone_flag }
  have hδ : ∀ j : Fin (1 + 1), IsSmoothIso x.surface ((family J).comap (Fin.succAbove j))
      (fun _ x => x) ∧ T.Carries (X := x.surface) (Y := (family J).comap (Fin.succAbove j))
        (fun _ x => x) x.orientation (T.comap (Fin.succAbove j) c) := fun j => by
    have h' := (isIso_comap_id x.surface).symm (ψ := fun _ x => x) fun _ _ => rfl
    have key : ∀ θ : Fin (0 + 1) → Fin (0 + 1), IsSmoothIso x.surface (x.surface.comap θ)
        (fun _ x => x) ∧ T.Carries (X := x.surface) (Y := x.surface.comap θ) (fun _ x => x)
          x.orientation (T.comap θ x.orientation) := fun θ => by
      obtain rfl : θ = id := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
      exact ⟨h'.isSmoothIso, T.carries_symm (isIso_comap_id x.surface) h' (fun _ _ => rfl)
        (T.comap_id x.orientation)⟩
    have h2 := (isIso_comap_comp σ (Fin.succAbove j) x.surface).isSmoothIso
    exact ⟨((key _).1.trans h2).trans (hσ.comap _), hT.carries_trans ((key _).1.trans h2)
      (hσ.comap _) (hT.carries_trans (key _).1 h2 (key _).2 (T.comap_comp σ (Fin.succAbove j)
        x.orientation)) (hT.carries_comap _ hσ hc)⟩
  refine .rel _ _ ⟨H, ⟨fun _ x => x, h1, (hδ 1).2, fun k => ?_⟩,
    FlaggedFamily.IsIso.exists_symm (x := H.pull (Fin.succAbove 0) .id) ⟨h0, ?_, fun k => ?_⟩⟩
  · have e := (IsEmbeddingFamily.refl (n := 0) x.surface.carrier).image_arcs_eq_self
      (fun _ _ => rfl) (x.flag k)
    exact e.symm
  · have h' := (hδ 0).1.symm (ψ := fun _ x => x) fun _ _ => rfl
    have h2 := hT.carries_trans h' h (hT.carries_symm (hδ 0).1 h' (fun _ _ => rfl) (hδ 0).2) ho
    exact h2
  · exact hf k

/-- A composite of the surfaces under two oriented surfaces with filling systems. -/
theorem FlaggedFamily.exists_isComposite_surface {α β γ : OpenClosedBoundary L} {n : ℕ}
    (x : FlaggedFamily T α β n P) (y : FlaggedFamily T β γ n P) {Z : SurfaceFamily α γ n} {i j}
    (h : SurfaceFamily.IsComposite x.surface y.surface Z i j) :
    ∃ z : FlaggedFamily T α γ n P, z.surface = Z ∧ ∃ i j, IsComposite x y z i j := by
  obtain ⟨c, hc⟩ := T.exists_glues h x.orientation y.orientation
  exact ⟨⟨Z, c, fun k => _, fun k => h.isFilling (x.isFilling_flag k) (y.isFilling_flag k),
    fun k l hkl => union_subset_union (image_mono (x.monotone_flag hkl))
      (image_mono (y.monotone_flag hkl))⟩, rfl, i, j, h, hc, fun _ => rfl⟩

/-- A family over an interval, with filling systems, from the thinnest strips to long strips. -/
theorem exists_isStrip_isLongStrip (hT : T.IsSmooth) (α : OpenBoundary L) (P : Type) [Preorder P] :
    ∃ x : FlaggedFamily T α.1 α.1 1 P,
      FlaggedFamily.IsStrip (.refl α.1) (x.pull (Fin.succAbove 1) .id) ∧
        (x.surface.comap (Fin.succAbove 0)).IsLongStrip := by
  obtain ⟨X, hX, hX'⟩ := exists_isLongStrip α.2
  obtain ⟨a⟩ := hT.nonempty X
  obtain ⟨a, ha⟩ : ∃ a : T.Or X, T.comap (Fin.succAbove 1) a = T.one hX := by
    rcases hT.eq_or_eq_neg (T.comap (Fin.succAbove 1) a) (T.one hX) with h | h
    · exact ⟨a, h⟩
    · exact ⟨T.neg a, by rw [T.comap_neg, h, T.neg_neg]⟩
  exact ⟨
    { surface := X
      orientation := a
      flag := fun _ => univ
      isFilling_flag := fun _ => (isFilling_iff (ExtendedSimplex.map (Fin.succAbove 1) default)).2
        (hX.isFilling_iff.2 rfl default)
      monotone_flag := monotone_const }, ⟨hX, ha⟩, hX'⟩

/-- The thinnest strips belong to the component of long strips. -/
theorem exists_joined_isLongStrip (hT : T.IsSmooth) (α : OpenBoundary L) (P : Type) [Preorder P] :
    ∃ s s' : FlaggedFamily T α.1 α.1 0 P, FlaggedFamily.IsStrip (.refl α.1) s ∧
      s'.surface.IsLongStrip ∧ (flagSystem T).joined α α (.of P) s s' := by
  obtain ⟨x, hx, hx'⟩ := exists_isStrip_isLongStrip hT α P
  exact ⟨x.pull (Fin.succAbove 1) .id, x.pull (Fin.succAbove 0) .id, hx, hx', .rel _ _
    ⟨x, ⟨_, .refl _⟩, ⟨_, .refl _⟩⟩⟩

/-- **Thick surfaces**: every oriented surface with filling systems belongs to the component of a
thick one. -/
theorem exists_joined_isThick (hT : T.IsSmooth) (x : FlaggedFamily T α.1 β.1 0 P) :
    ∃ z : FlaggedFamily T α.1 β.1 0 P, z.surface.IsThick ∧
      (flagSystem T).joined α β (.of P) x z := by
  obtain ⟨s, s', hs, hs', h⟩ := exists_joined_isLongStrip hT α P
  obtain ⟨t, t', ht, ht', h'⟩ := exists_joined_isLongStrip hT β P
  obtain ⟨Y, Z, i, j, i', j', hY, hZ, hZ'⟩ := exists_isThick x.surface hs' ht' id
  obtain ⟨y, rfl, hy⟩ := (s'.pull id .id).exists_isComposite_surface x hY
  obtain ⟨z, rfl, hz⟩ := y.exists_isComposite_surface (t'.pull id .id) hZ
  let W := (flagSystem T).components
  have key : ∀ {γ : OpenBoundary L} (s : FlaggedFamily T γ.1 γ.1 0 P),
      W.iso γ γ (.of P) s (s.pull id .id) := fun s =>
    (W.iso _ _ _).symm (GluingSystem.joined_of_iso s.exists_isIso_pull_id)
  have h1 : W.iso α β (.of P) x y := W.isComposite_iso (W.strip_isComposite (c := .of P) x hs) hy
    ((W.iso _ _ _).trans h (key s')) ((W.iso _ _ _).refl _)
  have h2 : W.iso α β (.of P) x z := W.isComposite_iso (W.isComposite_strip (c := .of P) x ht) hz h1
    ((W.iso _ _ _).trans h' (key t'))
  exact ⟨z, hZ', h2⟩

end StatementNotions.OpenModuli

end
