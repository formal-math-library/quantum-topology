import Canon.Lemmas.QuantumTrace.Components.SmoothSameFace
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# Sequences of straight diagonal exchanges and of face-wise isotopies

The sequences of `Surface.IdealTriangulation.IsMoveChain` join two ideal triangulations by
diagonal exchanges and by isotopies and re-indexings, and nothing is remembered of the faces.
The comparison of the quantum traces of two smooth ideal triangulations needs more of each
step: a diagonal exchange whose new diagonal is straight in the two old faces
(`Surface.IdealTriangulation.diagonalExchange`), and an isotopy whose final homeomorphism
carries every face onto the corresponding face, side by side.  This file describes the
sequences with such steps and reduces their existence to the connected components of the
surface, as is done for the coarser sequences in
`Canon.Lemmas.QuantumTrace.Components.MoveChain`.

## Main definitions

* `Surface.IdealTriangulation.IsFaceIsotopic T T' σ τ r`: a homeomorphism of the surface
  isotopic to the identity carries the face `f` of `T` onto the face `τ f` of `T'`, the side `j`
  into the side `j + r f`, and the edge `e` onto the edge `σ e`.
* `Surface.IdealTriangulation.IsFaceMoveChain P T T'`: the ideal triangulations `T` and `T'`
  are joined by a sequence of straight diagonal exchanges and of face-wise isotopies between
  triangulations in the class `P`.

## Main statements

* `Surface.IdealTriangulation.IsFaceMoveChain.isMoveChain`: such a sequence is a sequence of
  diagonal exchanges and re-indexings.
* `Surface.IdealTriangulation.IsFaceMoveChain.exists_extend`: a sequence on an open and closed
  set extends to the surface.
* `Surface.IdealTriangulation.IsFaceMoveChain.of_forall_isConnected`: sequences on the
  connected components give sequences on the surface.
* `Surface.IdealTriangulation.isFaceMoveChain_isSmooth_of_connected`: the reduction for the
  smooth ideal triangulations of an oriented surface.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace

universe uS uF uE u v t

namespace Surface

namespace IdealTriangulation

section FaceIsotopic

variable {S : Type*} [TopologicalSpace S] {F E F₀ E₀ : Type*}

/-- The ideal triangulations `T` and `T'` of the same surface are *isotopic face by face*: the
face `τ f` of `T'` has for sides, numbered from the side `r f`, the edges which correspond
under `σ` to the sides of the face `f` of `T`, and some homeomorphism of the surface onto
itself that is isotopic to the identity carries every edge `e` of `T` onto the edge `σ e` of
`T'` and every face `f` of `T` onto the face `τ f` of `T'`, through a homeomorphism of the
ideal triangle which sends the side `j` into the side `j + r f`. -/
def IsFaceIsotopic (T T' : IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3) :
    Prop :=
  (∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) ∧
    ∃ h : S ≃ₜ S, (Homeomorph.refl S).IsotopicB h ∧ (∀ e, h '' T.edgeSet e = T'.edgeSet (σ e)) ∧
      ∀ f, ∃ ψ : idealTriangle ≃ₜ idealTriangle,
        (∀ x, h (T.faceMap f x) = T'.faceMap (τ f) (ψ x)) ∧
        ∀ (j : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) j = 0 →
          ((ψ x : idealTriangle) : Fin 3 → ℝ) (j + r f) = 0

namespace IsFaceIsotopic

variable {T T' : IdealTriangulation S F E} {σ : E ≃ E} {τ : F ≃ F} {r : F → Fin 3}

/-- Ideal triangulations that are isotopic face by face are isotopic. -/
theorem isIsotopic (h : T.IsFaceIsotopic T' σ τ r) : T.IsIsotopic T' σ := by
  obtain ⟨_, g, hg, hedge, _⟩ := h
  exact ⟨g, hg, hedge⟩

/-- Two ideal triangulations with the same faces are isotopic face by face: the isotopy is
constant and nothing is re-indexed. -/
theorem of_sameFace (h : ∀ f, SameFace T T' f) :
    T.IsFaceIsotopic T' (Equiv.refl E) (Equiv.refl F) fun _ => 0 := by
  refine ⟨fun f k => ?_, Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_,
    fun f => ⟨Homeomorph.refl _, fun x => ?_, fun j x hx => ?_⟩⟩
  · rw [Equiv.refl_apply, Equiv.refl_apply, add_zero, (h f).1]
  · obtain ⟨f, k, rfl⟩ := T.side_surjective e
    rw [Equiv.refl_apply, ← (h f).edgeSet_side_eq k]
    exact image_id _
  · exact congrFun (h f).2 x
  · rw [add_zero]
    exact hx

/-- An ideal triangulation is isotopic face by face to each of its re-parametrisations: the
ideal triangulations with the same table of sides whose faces are its faces composed with
homeomorphisms of the ideal triangle that map every side onto itself.  The isotopy is constant
and nothing is re-indexed. -/
theorem of_faceMap_comp (hside : T'.side = T.side)
    (h : ∀ f : F, ∃ κ : idealTriangle ≃ₜ idealTriangle,
      (∀ x, T'.faceMap f x = T.faceMap f (κ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle),
        ((κ x : idealTriangle) : Fin 3 → ℝ) k = 0 ↔ (x : Fin 3 → ℝ) k = 0) :
    T.IsFaceIsotopic T' (Equiv.refl E) (Equiv.refl F) fun _ => 0 := by
  refine ⟨fun f k => ?_, Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_,
    fun f => ?_⟩
  · rw [Equiv.refl_apply, Equiv.refl_apply, add_zero, hside]
  · rw [Equiv.refl_apply]
    refine (image_id _).trans ?_
    ext s
    constructor
    · rintro ⟨f, k, x, hk, hx, rfl⟩
      obtain ⟨κ, hκf, hκs⟩ := h f
      refine ⟨f, k, κ.symm x, by rw [hside]; exact hk, ?_, ?_⟩
      · rw [← hκs (k + 2) (κ.symm x), Homeomorph.apply_symm_apply]
        exact hx
      · rw [hκf, Homeomorph.apply_symm_apply]
    · rintro ⟨f, k, x, hk, hx, rfl⟩
      obtain ⟨κ, hκf, hκs⟩ := h f
      exact ⟨f, k, κ x, by rw [← hside]; exact hk, (hκs (k + 2) x).2 hx, (hκf x).symm⟩
  · obtain ⟨κ, hκf, hκs⟩ := h f
    refine ⟨κ.symm, fun x => ?_, fun j x hx => ?_⟩
    · rw [Equiv.refl_apply, hκf, Homeomorph.apply_symm_apply]
      rfl
    · rw [add_zero, ← hκs j (κ.symm x), Homeomorph.apply_symm_apply]
      exact hx

/-- **A face-wise isotopy and a re-indexing in an open and closed set extend.**  If two ideal
triangulations of a surface have the same faces outside an open and closed set `U`, and their
restrictions to `U`, along the same maps, are isotopic face by face, then the two
triangulations are isotopic face by face. -/
theorem exists_extend {T T' : IdealTriangulation S F E} {U : Set S}
    {T₀ T₁ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E} {σ₀ : E₀ ≃ E₀}
    {τ₀ : F₀ ≃ F₀} {r₀ : F₀ → Fin 3} (hiso : T₀.IsFaceIsotopic T₁ σ₀ τ₀ r₀) (hU : IsClopen U)
    (h : IsRestriction T U T₀ a b) (h' : IsRestriction T' U T₁ a b)
    (hout : ∀ f ∉ range a, SameFace T T' f) :
    ∃ (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3), T.IsFaceIsotopic T' σ τ r := by
  classical
  obtain ⟨hside, g₀, hg₀, hedge, hface⟩ := hiso
  obtain ⟨g, hg, hgU, hgout⟩ := hg₀.exists_extend_clopen hU
  let σ : E ≃ E := Equiv.Perm.extendDomain σ₀ (Equiv.ofInjective b h.edge_injective)
  let τ : F ≃ F := Equiv.Perm.extendDomain τ₀ (Equiv.ofInjective a h.face_injective)
  have hσb : ∀ e₀, σ (b e₀) = b (σ₀ e₀) := fun e₀ =>
    Equiv.Perm.extendDomain_apply_image σ₀ (Equiv.ofInjective b h.edge_injective) e₀
  have hσ : ∀ e ∉ range b, σ e = e := fun e he =>
    Equiv.Perm.extendDomain_apply_not_subtype σ₀ (Equiv.ofInjective b h.edge_injective) he
  have hτa : ∀ f₀, τ (a f₀) = a (τ₀ f₀) := fun f₀ =>
    Equiv.Perm.extendDomain_apply_image τ₀ (Equiv.ofInjective a h.face_injective) f₀
  have hτ : ∀ f ∉ range a, τ f = f := fun f hf =>
    Equiv.Perm.extendDomain_apply_not_subtype τ₀ (Equiv.ofInjective a h.face_injective) hf
  refine ⟨σ, τ, Function.extend a r₀ 0, fun f k => ?_, g, hg, fun e => ?_, fun f => ?_⟩
  · by_cases hf : f ∈ range a
    · obtain ⟨f₀, rfl⟩ := hf
      rw [hτa, h.face_injective.extend_apply, h'.side_eq, hside, h.side_eq, hσb]
    · have h1 : Function.extend a r₀ 0 f = 0 := Function.extend_apply' _ _ _ hf
      rw [hτ f hf, h1, add_zero, ← (hout f hf).1, hσ _ fun ⟨e₀, he₀⟩ =>
        h.side_ne_edge hU hf k e₀ he₀.symm]
  · by_cases he : e ∈ range b
    · obtain ⟨e₀, rfl⟩ := he
      rw [hσb, ← h'.image_edgeSet, ← hedge, ← h.image_edgeSet, image_image, image_image]
      exact image_congr fun x _ => hgU x
    · rw [hσ e he, h.edgeSet_eq_of_sameFace h' hout he]
      have hsub : T.edgeSet e ⊆ Uᶜ := by
        rcases T.edgeSet_subset_or_subset_compl hU e with h1 | h1
        · exact absurd (by rw [h.range_edge hU]; exact h1) he
        · exact h1
      refine (image_congr fun x hx => hgout x (hsub hx)).trans ?_
      exact image_id' _
  · by_cases hf : f ∈ range a
    · obtain ⟨f₀, rfl⟩ := hf
      obtain ⟨ψ, hψ, hψs⟩ := hface f₀
      refine ⟨ψ, fun x => ?_, fun j x hx => ?_⟩
      · rw [hτa, ← h.faceMap_eq, hgU, hψ, h'.faceMap_eq]
      · rw [h.face_injective.extend_apply]
        exact hψs j x hx
    · refine ⟨Homeomorph.refl _, fun x => ?_, fun j x hx => ?_⟩
      · have hsub : T.faceSet f ⊆ Uᶜ := by
          rcases T.faceSet_subset_or_subset_compl hU f with h1 | h1
          · exact absurd (by rw [h.range_face]; exact h1) hf
          · exact h1
        rw [hτ f hf, hgout _ (hsub ⟨x, rfl⟩)]
        exact congrFun (hout f hf).2 x
      · have h1 : Function.extend a r₀ 0 f = 0 := Function.extend_apply' _ _ _ hf
        rw [h1, add_zero]
        exact hx

end IsFaceIsotopic

end FaceIsotopic

section Exchange

variable {S : Type*} [TopologicalSpace S] {F E F₀ E₀ : Type*} [DecidableEq F] [DecidableEq F₀]

/-- **A straight diagonal exchange in an open and closed set extends.**  The straight diagonal
exchange of a restriction of an ideal triangulation to an open and closed set is a restriction
of the straight diagonal exchange of the triangulation in the same square. -/
theorem IsRestriction.diagonalExchange {T : IdealTriangulation S F E} {U : Set S}
    {T₀ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E} (h : IsRestriction T U T₀ a b)
    (hU : IsClopen U) {g₁ g₂ : F₀} {k₁ k₂ : Fin 3} (hg : g₁ ≠ g₂)
    (hd : T₀.side g₁ k₁ = T₀.side g₂ k₂) (hne : a g₁ ≠ a g₂)
    (hd' : T.side (a g₁) k₁ = T.side (a g₂) k₂) :
    IsRestriction (T.diagonalExchange hne hd') U (T₀.diagonalExchange hg hd) a b := by
  refine ⟨h.face_injective, h.edge_injective,
    ((h.isSubLabelling hU).flipSide g₁ k₁ g₂ k₂).side_eq, fun f x => ?_⟩
  rw [diagonalExchange_faceMap, diagonalExchange_faceMap]
  by_cases h1 : f = g₁
  · subst h1
    rw [DiagonalExchange.face_fst, DiagonalExchange.face_fst]
    split_ifs
    · exact h.faceMap_eq f _
    · exact h.faceMap_eq g₂ _
  · by_cases h2 : f = g₂
    · subst h2
      rw [DiagonalExchange.face_snd hg, DiagonalExchange.face_snd hne]
      split_ifs
      · exact h.faceMap_eq g₁ _
      · exact h.faceMap_eq f _
    · rw [DiagonalExchange.face_of_ne h1 h2,
        DiagonalExchange.face_of_ne (fun e => h1 (h.face_injective e))
          fun e => h2 (h.face_injective e)]
      exact h.faceMap_eq f x

omit [DecidableEq F₀] in
/-- The straight diagonal exchange keeps the faces outside the square. -/
theorem sameFace_diagonalExchange (T : IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) :
    SameFace T (T.diagonalExchange hf hd) f := by
  refine ⟨funext fun k => (flipSide_of_ne T.side f₁ k₁ f₂ k₂ h₁ h₂ k).symm, funext fun x => ?_⟩
  rw [diagonalExchange_faceMap, DiagonalExchange.face_of_ne h₁ h₂]
  rfl

end Exchange

section Chain

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [DecidableEq F]

/-- The ideal triangulations `T` and `T'` of the same surface are joined by a finite sequence of
ideal triangulations in the class `P`, each of them obtained from the previous one by a
straight diagonal exchange in a square of two different faces
(`Surface.IdealTriangulation.diagonalExchange`) or by an isotopy and a re-indexing that carry
the faces onto the faces (`Surface.IdealTriangulation.IsFaceIsotopic`).  Such a sequence is a
sequence in the sense of `Surface.IdealTriangulation.IsMoveChain` whose steps remember the
faces. -/
inductive IsFaceMoveChain (P : IdealTriangulation S F E → Prop) :
    IdealTriangulation S F E → IdealTriangulation S F E → Prop
  | exchange (T : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
      (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
      P T → P (T.diagonalExchange hf hd) → IsFaceMoveChain P T (T.diagonalExchange hf hd)
  | reindex (T T' : IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3) :
      P T → P T' → T.IsFaceIsotopic T' σ τ r → IsFaceMoveChain P T T'
  | trans (T T' T'' : IdealTriangulation S F E) :
      IsFaceMoveChain P T T' → IsFaceMoveChain P T' T'' → IsFaceMoveChain P T T''

namespace IsFaceMoveChain

variable {P : IdealTriangulation S F E → Prop} {T T' : IdealTriangulation S F E}

/-- A sequence in a class is a sequence in every larger class. -/
theorem mono {Q : IdealTriangulation S F E → Prop} (hPQ : ∀ T, P T → Q T)
    (h : IsFaceMoveChain P T T') : IsFaceMoveChain Q T T' := by
  induction h with
  | exchange T f₁ k₁ f₂ k₂ hf hd hT hT' =>
    exact IsFaceMoveChain.exchange T f₁ k₁ f₂ k₂ hf hd (hPQ T hT) (hPQ _ hT')
  | reindex T T' σ τ r hT hT' hiso =>
    exact IsFaceMoveChain.reindex T T' σ τ r (hPQ T hT) (hPQ T' hT') hiso
  | trans T T' T'' _ _ ih ih' => exact IsFaceMoveChain.trans T T' T'' ih ih'

/-- The last triangulation of a sequence is in the class. -/
theorem right (h : IsFaceMoveChain P T T') : P T' := by
  induction h with
  | exchange _ _ _ _ _ _ _ _ hT' => exact hT'
  | reindex _ _ _ _ _ _ hT' _ => exact hT'
  | trans _ _ _ _ _ _ ih => exact ih

/-- **A sequence of straight diagonal exchanges and face-wise isotopies is a sequence of
diagonal exchanges and of isotopies and re-indexings.** -/
theorem isMoveChain (h : IsFaceMoveChain P T T') : IsMoveChain P T T' := by
  induction h with
  | exchange T f₁ k₁ f₂ k₂ hf hd hT hT' =>
    exact IsMoveChain.exchange T _ f₁ k₁ f₂ k₂ hT hT' hf
      (T.isDiagonalExchange_diagonalExchange hf hd)
  | reindex T T' σ τ r hT hT' hiso =>
    exact IsMoveChain.reindex T T' σ τ r hT hT' hiso.isIsotopic hiso.1
  | trans T T' T'' _ _ ih ih' => exact IsMoveChain.trans T T' T'' ih ih'

/-- Two ideal triangulations in the class with the same faces are joined by a sequence: the
isotopy is constant and nothing is re-indexed. -/
theorem of_sameFace (hT : P T) (hT' : P T') (h : ∀ f, SameFace T T' f) :
    IsFaceMoveChain P T T' :=
  IsFaceMoveChain.reindex T T' (Equiv.refl E) (Equiv.refl F) (fun _ => 0) hT hT'
    (IsFaceIsotopic.of_sameFace h)

/-- **A sequence on an open and closed set extends to the surface.**  Let `U` be an open and
closed set, and suppose that putting an ideal triangulation of `U` in the class `P₀` in place
of the faces in `U` of an ideal triangulation of the surface in the class `P` gives an ideal
triangulation in the class `P`.  Then a sequence of ideal triangulations of `U` in the class
`P₀`, starting at a restriction of `T`, is the restriction of a sequence of ideal
triangulations of the surface in the class `P` starting at `T`, with the same faces as `T`
outside `U`. -/
theorem exists_extend {F₀ E₀ : Type*} [DecidableEq F₀] {U : Set S} (hU : IsClopen U)
    {P₀ : IdealTriangulation U F₀ E₀ → Prop} {a : F₀ → F} {b : E₀ → E}
    (hP : ∀ (T T' : IdealTriangulation S F E) (T₁ : IdealTriangulation U F₀ E₀), P T →
      IsRestriction T' U T₁ a b → (∀ f ∉ range a, SameFace T T' f) → P₀ T₁ → P T')
    {T₀ T₁ : IdealTriangulation U F₀ E₀} (hc : IsFaceMoveChain P₀ T₀ T₁)
    (T : IdealTriangulation S F E) (hT : P T) (h : IsRestriction T U T₀ a b) :
    ∃ T' : IdealTriangulation S F E, IsRestriction T' U T₁ a b ∧
      (∀ f ∉ range a, SameFace T T' f) ∧ IsFaceMoveChain P T T' := by
  induction hc generalizing T with
  | exchange T₀ g₁ k₁ g₂ k₂ hg hd _ hT₁ =>
    have hne : a g₁ ≠ a g₂ := fun e => hg (h.face_injective e)
    have hd' : T.side (a g₁) k₁ = T.side (a g₂) k₂ := by rw [h.side_eq, h.side_eq, hd]
    have h' := h.diagonalExchange hU hg hd hne hd'
    have hout : ∀ f ∉ range a, SameFace T (T.diagonalExchange hne hd') f := fun f hf =>
      T.sameFace_diagonalExchange hne hd' (fun e => hf ⟨g₁, e.symm⟩) fun e => hf ⟨g₂, e.symm⟩
    exact ⟨T.diagonalExchange hne hd', h', hout,
      IsFaceMoveChain.exchange T (a g₁) k₁ (a g₂) k₂ hne hd' hT (hP T _ _ hT h' hout hT₁)⟩
  | reindex T₀ T₁ σ₀ τ₀ r₀ _ hT₁ hiso =>
    obtain ⟨T', h', hout⟩ := T.exists_isRestriction_sameFace hU h.face_injective
      h.edge_injective h.range_face (h.range_edge hU) T₁
    obtain ⟨σ, τ, r, hiso'⟩ := hiso.exists_extend hU h h' hout
    exact ⟨T', h', hout,
      IsFaceMoveChain.reindex T T' σ τ r hT (hP T T' T₁ hT h' hout hT₁) hiso'⟩
  | trans T₀ T₁ T₂ _ _ ih ih' =>
    obtain ⟨T', h', hout, hc⟩ := ih T hT h
    obtain ⟨T'', h'', hout', hc'⟩ := ih' T' hc.right h'
    exact ⟨T'', h'', fun f hf => (hout f hf).trans (hout' f hf),
      IsFaceMoveChain.trans T T' T'' hc hc'⟩

end IsFaceMoveChain

end Chain

/-- **Sequences on the connected components give sequences on the surface.**  Let `P` be a
class of ideal triangulations of a surface, kept by the re-indexings, and for every open and
closed set `C` let `P₀ C` be a class of ideal triangulations of `C`, such that the restrictions
to `C` of the triangulations in `P` are in `P₀ C`, and that putting a triangulation in `P₀ C` in
place of the faces in `C` of a triangulation in `P` gives a triangulation in `P`.  If, on every
connected component `C`, any two triangulations in the class `P₀ C` are joined by a sequence of
straight diagonal exchanges and face-wise isotopies in that class, then any two triangulations
in the class `P` are joined by such a sequence in the class `P`. -/
theorem IsFaceMoveChain.of_forall_isConnected {S : Type uS} [TopologicalSpace S] {F : Type uF}
    {E : Type uE} [DecidableEq F] {P : IdealTriangulation S F E → Prop}
    (P₀ : ∀ (C : Set S) (F₀ : Type uF) (E₀ : Type uE), IdealTriangulation C F₀ E₀ → Prop)
    (hreindex : ∀ (T : IdealTriangulation S F E) (τ : F ≃ F) (σ : E ≃ E), P T →
      P (T.reindexBoth τ σ))
    (hres : ∀ (C : Set S), IsClopen C → ∀ (F₀ : Type uF) (E₀ : Type uE)
      (T : IdealTriangulation S F E) (T₀ : IdealTriangulation C F₀ E₀) (a : F₀ → F)
      (b : E₀ → E), P T → IsRestriction T C T₀ a b → P₀ C F₀ E₀ T₀)
    (hglue : ∀ (C : Set S), IsClopen C → ∀ (F₀ : Type uF) (E₀ : Type uE)
      (T T' : IdealTriangulation S F E) (T₁ : IdealTriangulation C F₀ E₀) (a : F₀ → F)
      (b : E₀ → E), P T → IsRestriction T' C T₁ a b → (∀ f ∉ range a, SameFace T T' f) →
      P₀ C F₀ E₀ T₁ → P T')
    (hconn : ∀ (C : Set S), IsClopen C → IsConnected C → ∀ (F₀ : Type uF) (E₀ : Type uE)
      [DecidableEq F₀] (T₀ T₁ : IdealTriangulation C F₀ E₀), P₀ C F₀ E₀ T₀ → P₀ C F₀ E₀ T₁ →
      IsFaceMoveChain (P₀ C F₀ E₀) T₀ T₁)
    {T T' : IdealTriangulation S F E} (hT : P T) (hT' : P T') : IsFaceMoveChain P T T' := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  -- sequences towards a triangulation with the same faces and edges in the components
  have main : ∀ T'' : IdealTriangulation S F E, P T'' → ∀ (n : ℕ) (T₂ : IdealTriangulation S F E),
      P T₂ → SameParts T₂ T'' → {f | ¬SameFace T₂ T'' f}.ncard = n →
      IsFaceMoveChain P T₂ T'' := by
    intro T'' hT'' n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T₂ hT₂ hparts hn
    by_cases hall : ∀ f, SameFace T₂ T'' f
    · exact IsFaceMoveChain.of_sameFace hT₂ hT'' hall
    · obtain ⟨f₀, hf₀⟩ := not_forall.1 hall
      obtain ⟨x, hx⟩ := T₂.faceSet_nonempty f₀
      have hC : IsClopen (connectedComponent x) := T₂.isClopen_connectedComponent x
      have hf₀C : T₂.faceSet f₀ ⊆ connectedComponent x :=
        (T₂.isPreconnected_faceSet f₀).subset_connectedComponent hx
      have h := T₂.isRestriction_restrictClopen hC
      obtain ⟨T₁, h₁⟩ := T''.exists_isRestriction_of_range hC
        (a := (Subtype.val : {f : F // T₂.faceSet f ⊆ connectedComponent x} → F))
        (b := (Subtype.val : {e : E // T₂.edgeSet e ⊆ connectedComponent x} → E))
        Subtype.val_injective Subtype.val_injective
        (by rw [Subtype.range_coe_subtype]; ext f; exact (hparts _ hC).1 f)
        (by rw [Subtype.range_coe_subtype]; ext e; exact (hparts _ hC).2 e)
      have hc := hconn _ hC isConnected_connectedComponent _ _ (T₂.restrictClopen hC) T₁
        (hres _ hC _ _ T₂ _ _ _ hT₂ h) (hres _ hC _ _ T'' _ _ _ hT'' h₁)
      obtain ⟨T₃, h₃, hout, hchain⟩ := hc.exists_extend hC
        (fun A A' A₁ hA hA' hAout hA₁ => hglue _ hC _ _ A A' A₁ _ _ hA hA' hAout hA₁) T₂ hT₂ h
      have hin : ∀ f, T₂.faceSet f ⊆ connectedComponent x → SameFace T₃ T'' f := fun f hf =>
        ⟨funext fun k => (h₃.side_eq ⟨f, hf⟩ k).trans (h₁.side_eq ⟨f, hf⟩ k).symm,
          funext fun y => (h₃.faceMap_eq ⟨f, hf⟩ y).symm.trans (h₁.faceMap_eq ⟨f, hf⟩ y)⟩
      have hout' : ∀ f, ¬T₂.faceSet f ⊆ connectedComponent x → SameFace T₃ T₂ f := fun f hf =>
        (hout f (by rw [Subtype.range_coe_subtype]; exact hf)).symm
      have hcases : ∀ f, SameFace T₃ T'' f ∨ SameFace T₃ T₂ f := fun f => by
        by_cases hf : T₂.faceSet f ⊆ connectedComponent x
        · exact Or.inl (hin f hf)
        · exact Or.inr (hout' f hf)
      have hlt : {f | ¬SameFace T₃ T'' f}.ncard < n := by
        rw [← hn]
        refine ncard_lt_ncard ⟨fun f hf => ?_, fun hsub => ?_⟩ (toFinite _)
        · rcases hcases f with h1 | h1
          · exact absurd h1 hf
          · exact fun h2 => hf (h1.trans h2)
        · exact hsub hf₀ (hin f₀ hf₀C)
      exact IsFaceMoveChain.trans T₂ T₃ T'' hchain
        (ih _ hlt T₃ hchain.right (hparts.of_sameFace hcases) rfl)
  -- re-index the second triangulation along the components
  obtain ⟨τ, hτ⟩ := exists_equiv_subset_iff (A := T.faceSet) (A' := T'.faceSet)
    T.isPreconnected_faceSet T'.isPreconnected_faceSet T.faceSet_nonempty T'.faceSet_nonempty
    fun x => (T.restrictClopen (T.isClopen_connectedComponent x)).card_faces_eq_card_faces
      (T'.restrictClopen (T.isClopen_connectedComponent x))
  obtain ⟨σ, hσ⟩ := exists_equiv_subset_iff (A := T.edgeSet) (A' := T'.edgeSet)
    (fun e => (T.isConnected_edgeSet e).isPreconnected)
    (fun e => (T'.isConnected_edgeSet e).isPreconnected) T.edgeSet_nonempty T'.edgeSet_nonempty
    fun x => (T.restrictClopen (T.isClopen_connectedComponent x)).card_edges_eq_card_edges
      (T'.restrictClopen (T.isClopen_connectedComponent x))
  have hparts : SameParts T (T'.reindexBoth τ σ) := fun D hD =>
    ⟨fun f => hτ D hD f, fun e => by rw [reindexBoth_edgeSet]; exact hσ D hD e⟩
  refine IsFaceMoveChain.trans T (T'.reindexBoth τ σ) T'
    (main _ (hreindex T' τ σ hT') _ T hT hparts rfl) ?_
  refine IsFaceMoveChain.reindex _ T' σ τ (fun _ => 0) (hreindex T' τ σ hT') hT'
    ⟨fun f k => ?_, Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_,
      fun f => ⟨Homeomorph.refl _, fun x => ?_, fun j x hx => ?_⟩⟩
  · rw [add_zero, reindexBoth_side, Equiv.apply_symm_apply]
  · rw [reindexBoth_edgeSet]
    exact image_id _
  · rw [reindexBoth_faceMap]
    rfl
  · rw [add_zero]
    exact hx

/-- **Sequences of smooth ideal triangulations with straight exchanges and face-wise isotopies,
reduced to connected surfaces.**  Suppose that any two smooth ideal triangulations of a
connected smooth oriented surface, with the same index sets, are joined by a sequence of smooth
ideal triangulations in which each is obtained from the previous one by a straight diagonal
exchange or by a face-wise isotopy and a re-indexing.  Then the same holds for every smooth
oriented surface, connected or not. -/
theorem isFaceMoveChain_isSmooth_of_connected
    (hconn : ∀ (S' : Type u) [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
      [IsManifold (𝓡∂ 2) ∞ S'] [ConnectedSpace S'] (o' : Manifold.Orientation (𝓡∂ 2) S')
      (F' : Type v) (E' : Type t) [DecidableEq F'] (lam lam' : IdealTriangulation S' F' E'),
      lam.IsSmooth (𝓡∂ 2) o' → lam'.IsSmooth (𝓡∂ 2) o' →
        IsFaceMoveChain (IsSmooth (𝓡∂ 2) o') lam lam')
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type t}
    [DecidableEq F] {lam lam' : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) : IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) lam lam' := by
  refine IsFaceMoveChain.of_forall_isConnected (P := IsSmooth (𝓡∂ 2) o)
    (fun C F₀ E₀ T₀ => ∀ hC : IsOpen C, IsSmooth (𝓡∂ 2) (o.restrictOpens ⟨C, hC⟩)
      (T₀ : IdealTriangulation (⟨C, hC⟩ : Opens S) F₀ E₀))
    (fun T τ σ hT => hT.reindexBoth τ σ)
    (fun C _ F₀ E₀ T T₀ a b hT hr hC => hT.of_isRestriction (U := ⟨C, hC⟩) hr)
    (fun C hC F₀ E₀ T T' T₁ a b hT hr hout hT₁ =>
      hT.of_isRestriction_of_sameFace (U := ⟨C, hC.isOpen⟩) hr hout (hT₁ hC.isOpen))
    (fun C hC hCc F₀ E₀ _ T₀ T₁ hT₀ hT₁ => ?_) h h'
  have : ConnectedSpace (⟨C, hC.isOpen⟩ : Opens S) := isConnected_iff_connectedSpace.1 hCc
  exact (hconn (⟨C, hC.isOpen⟩ : Opens S) (o.restrictOpens ⟨C, hC.isOpen⟩) F₀ E₀ T₀ T₁
    (hT₀ hC.isOpen) (hT₁ hC.isOpen)).mono fun T hT _ => hT

end IdealTriangulation

end Surface
