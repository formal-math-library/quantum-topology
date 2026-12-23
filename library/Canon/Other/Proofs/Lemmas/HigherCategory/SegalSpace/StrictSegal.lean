import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Invertible edges of a fibrant Segal space

In a simplicial space whose low faces are Kan fibrations, with trivial fibrations onto the two
composable edges and onto the two triangles at an edge, composition with an invertible edge is a
homotopy equivalence of the spaces of edges out of a point. Hence the space of chains `f`, `g`,
`k` with `g` after `f` and `k` after `g` equal to identities is trivially fibred over the space of
invertible edges, and completeness may be tested on it.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift snd fst)

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc SSet.yonedaEquiv_const

universe u

namespace Canon

variable {E B : SSet.{u}}

/-- Two points of a Kan complex lie in one component exactly when they are homotopic. -/
theorem isHomotopic_iff_π₀ [SSet.KanComplex B] {a b : (Δ[0] : SSet.{u}) ⟶ B} :
    IsHomotopic a b ↔
      SSet.π₀.mk (SSet.yonedaEquiv a) = SSet.π₀.mk (SSet.yonedaEquiv b) := by
  constructor
  · intro h
    obtain ⟨H, hH₀, hH₁⟩ := h.exists_homotopy
    let e : (Δ[1] : SSet.{u}) ⟶ B :=
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
    refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv e) ?_ ?_) <;>
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp] <;> congr 1
    · rw [← hH₀, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      exact SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
        ext i; fin_cases i; rfl))
    · rw [← hH₁, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      exact SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
        ext i; fin_cases i; rfl))
  · intro h
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
    refine .of_homotopy (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) ?_ ?_ <;>
      apply SSet.yonedaEquiv.injective <;> rw [← Category.assoc]
    · rw [show SSet.ι₀ ≫ snd _ _ = SSet.stdSimplex.δ (1 : Fin 2) from
        SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
          ext i; fin_cases i; rfl)), SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, e.src_eq]
    · rw [show SSet.ι₁ ≫ snd _ _ = SSet.stdSimplex.δ (0 : Fin 2) from
        SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by
          ext i; fin_cases i; rfl)), SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, e.tgt_eq]

/-- The point is a Kan complex. -/
theorem kanComplex_point : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

/-- The image of a Kan fibration is a union of components. -/
theorem exists_lift_of_isHomotopic [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
    (x : (Δ[0] : SSet.{u}) ⟶ E) {b : (Δ[0] : SSet.{u}) ⟶ B} (h : IsHomotopic (x ≫ p) b) :
    ∃ x', x' ≫ p = b ∧ IsHomotopic x x' := by
  have : SSet.KanComplex E := isFibrant_of_fibration p
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (isHomotopic_iff_π₀.1 h)
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom p x 1 (SSet.yonedaEquiv.symm e.edge)
    (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, Equiv.symm_apply_apply])
  refine ⟨SSet.stdSimplex.δ (0 : Fin 2) ≫ y, ?_, isHomotopic_iff_π₀.2
    (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv y) ?_ ?_))⟩
  · rw [Category.assoc, hy', SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      Equiv.symm_apply_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hy]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- The faces of an edge. -/
def face₁ (X : SimplicialSpace.{u}) (i : Fin 2) : X _⦋1⦌ ⟶ X _⦋0⦌ := X.δ i

/-- The faces of a triangle. -/
def face₂ (X : SimplicialSpace.{u}) (i : Fin 3) : X _⦋2⦌ ⟶ X _⦋1⦌ := X.δ i

/-- The faces of a tetrahedron. -/
def face₃ (X : SimplicialSpace.{u}) (i : Fin 4) : X _⦋3⦌ ⟶ X _⦋2⦌ := X.δ i

/-- The degenerate edge of a point. -/
def deg₀ (X : SimplicialSpace.{u}) : X _⦋0⦌ ⟶ X _⦋1⦌ := X.σ 0

/-- The degenerate triangles of an edge. -/
def deg₁ (X : SimplicialSpace.{u}) (i : Fin 2) : X _⦋1⦌ ⟶ X _⦋2⦌ := X.σ i

theorem δ_two_δ_one : X.face₂ 2 ≫ X.face₁ 1 = X.face₂ 1 ≫ X.face₁ 1 :=
  X.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl

theorem δ_one_δ_zero : X.face₂ 1 ≫ X.face₁ 0 = X.face₂ 0 ≫ X.face₁ 0 :=
  X.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl

theorem δ_two_δ_zero : X.face₂ 2 ≫ X.face₁ 0 = X.face₂ 0 ≫ X.face₁ 1 :=
  X.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)

theorem δ_three_δ_one : X.face₃ 3 ≫ X.face₂ 1 = X.face₃ 1 ≫ X.face₂ 2 :=
  X.δ_comp_δ (i := (1 : Fin 3)) (j := 2) (by decide)

/-- The fibrancy and Segal properties used here: the spaces are Kan complexes, the faces of
edges and the long edge of a triangle are fibrations, so are the two edges at either outer vertex
of a triangle, and the composable edges of a triangle and two triangles of a tetrahedron with
the spine among their edges are trivial fibrations. -/
structure IsStrictSegal (X : SimplicialSpace.{u}) : Prop where
  kanComplex : ∀ a, SSet.KanComplex (X.obj a)
  fibration_edge : ∀ i : Fin 2, Fibration (X.face₁ i)
  fibration_composite : Fibration (X.face₂ 1)
  horn₀ : J.rlp (pullback.lift (X.face₂ 2) (X.face₂ 1) δ_two_δ_one)
  horn₂ : J.rlp (pullback.lift (X.face₂ 1) (X.face₂ 0) δ_one_δ_zero)
  triangle : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (pullback.lift (X.face₂ 2) (X.face₂ 0) δ_two_δ_zero)
  tetrahedron : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (pullback.lift (X.face₃ 3) (X.face₃ 1) δ_three_δ_one)

theorem σ_δ_one : X.deg₀ ≫ X.face₁ 1 = 𝟙 _ :=
  X.δ_comp_σ_succ (i := (0 : Fin 1))

theorem σ_δ_zero : X.deg₀ ≫ X.face₁ 0 = 𝟙 _ :=
  X.δ_comp_σ_self (i := (0 : Fin 1))

/-- An edge followed, in a triangle, by one composing with it exactly to an identity. -/
def HasLeftInverse (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) : Prop :=
  ∃ (s : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌) (z : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌),
    s ≫ X.face₂ 2 = f ∧ s ≫ X.face₂ 1 = z ≫ X.deg₀

/-- An edge preceded, in a triangle, by one composing with it exactly to an identity. -/
def HasRightInverse (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) : Prop :=
  ∃ (t : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌) (z : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌),
    t ≫ X.face₂ 0 = f ∧ t ≫ X.face₂ 1 = z ≫ X.deg₀

/-- The space of triangles whose long edge is an identity. -/
noncomputable abbrev retractions (X : SimplicialSpace.{u}) : SSet.{u} :=
  pullback (X.face₂ 1) (X.deg₀)

/-- The first edge of a triangle whose long edge is an identity. -/
noncomputable abbrev retractionEdge (X : SimplicialSpace.{u}) : X.retractions ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ X.face₂ 2

/-- The second edge of a triangle whose long edge is an identity. -/
noncomputable abbrev retractionInverse (X : SimplicialSpace.{u}) : X.retractions ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ X.face₂ 0

/-- The space of chains of three edges each adjacent two of which compose to identities. -/
noncomputable abbrev invertibleChains (X : SimplicialSpace.{u}) : SSet.{u} :=
  pullback X.retractionInverse X.retractionEdge

/-- The first edge of a chain. -/
noncomputable abbrev chainEdge (X : SimplicialSpace.{u}) : X.invertibleChains ⟶ X _⦋1⦌ :=
  pullback.fst _ _ ≫ X.retractionEdge

namespace IsStrictSegal

variable (hX : X.IsStrictSegal)
include hX

/-- Having a left inverse depends only on the component. -/
theorem hasLeftInverse_of_isHomotopic {f f' : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌}
    (hf : HasLeftInverse f) (h : IsHomotopic f f') : HasLeftInverse f' := by
  have := hX.kanComplex
  have : Fibration X.retractionEdge := by
    rw [fibration_iff]
    intro A B' i hi
    refine ⟨fun {u v} w ↦ ?_⟩
    have hz : u ≫ pullback.snd _ _ = i ≫ v ≫ X.face₁ 1 := by
      rw [← reassoc_of% w.w, δ_two_δ_one, pullback.condition_assoc, σ_δ_one, Category.comp_id]
    obtain ⟨l, hl, hl₂, hl₁⟩ := exists_lift_pullback hX.horn₀ hi
      (a := v) (b := v ≫ X.face₁ 1 ≫ X.deg₀)
      (u := u ≫ pullback.fst _ _) (by simp only [Category.assoc, σ_δ_one, Category.comp_id])
      (by simpa using w.w) (by rw [← reassoc_of% hz, Category.assoc, pullback.condition])
    exact CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ X.face₁ 1) (by simpa using hl₁),
      pullback.hom_ext (by simpa using hl) (by simpa using hz.symm), by simpa using hl₂⟩
  obtain ⟨s, z, hs, hz⟩ := hf
  obtain ⟨x, hx, -⟩ := exists_lift_of_isHomotopic X.retractionEdge (pullback.lift s z hz)
    (b := f') (by simpa [hs] using h)
  exact ⟨x ≫ pullback.fst _ _, x ≫ pullback.snd _ _, by simpa using hx,
    by simp only [Category.assoc, pullback.condition]⟩

/-- Having a right inverse depends only on the component. -/
theorem hasRightInverse_of_isHomotopic {f f' : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌}
    (hf : HasRightInverse f) (h : IsHomotopic f f') : HasRightInverse f' := by
  have := hX.kanComplex
  have : Fibration X.retractionInverse := by
    rw [fibration_iff]
    intro A B' i hi
    refine ⟨fun {u v} w ↦ ?_⟩
    have hz : u ≫ pullback.snd _ _ = i ≫ v ≫ X.face₁ 0 := by
      rw [← reassoc_of% w.w, ← δ_one_δ_zero, pullback.condition_assoc, σ_δ_zero, Category.comp_id]
    obtain ⟨l, hl, hl₁, hl₂⟩ := exists_lift_pullback hX.horn₂ hi
      (a := v ≫ X.face₁ 0 ≫ X.deg₀) (b := v)
      (u := u ≫ pullback.fst _ _) (by simp only [Category.assoc, σ_δ_zero, Category.comp_id])
      (by rw [← reassoc_of% hz, Category.assoc, pullback.condition]) (by simpa using w.w)
    exact CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ X.face₁ 0) (by simpa using hl₁),
      pullback.hom_ext (by simpa using hl) (by simpa using hz.symm), by simpa using hl₂⟩
  obtain ⟨s, z, hs, hz⟩ := hf
  obtain ⟨x, hx, -⟩ := exists_lift_of_isHomotopic X.retractionInverse (pullback.lift s z hz)
    (b := f') (by simpa [hs] using h)
  exact ⟨x ≫ pullback.fst _ _, x ≫ pullback.snd _ _, by simpa using hx,
    by simp only [Category.assoc, pullback.condition]⟩

/-- An edge is invertible exactly when it has exact one-sided inverses. -/
theorem isInvertibleEdge_iff (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) :
    X.IsInvertibleEdge (SSet.yonedaEquiv f) ↔ HasLeftInverse f ∧ HasRightInverse f := by
  have := hX.kanComplex
  have := hX.fibration_composite
  constructor
  · rintro ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩
    have key : ∀ (s : (X _⦋2⦌) _⦋0⦌) (z : (X _⦋0⦌) _⦋0⦌) (i : Fin 3),
        SSet.π₀.mk ((X.face₂ i).app _ s) = SSet.π₀.mk (SSet.yonedaEquiv f) →
        SSet.π₀.mk ((X.face₂ 1).app _ s) = SSet.π₀.mk (X.deg₀.app _ z) →
        ∃ s' z', s' ≫ X.face₂ 1 = z' ≫ X.deg₀ ∧
          IsHomotopic (s' ≫ X.face₂ i) f := by
      intro s z i hs hz
      obtain ⟨s', hs', hss'⟩ := exists_lift_of_isHomotopic (X.face₂ 1)
        (SSet.yonedaEquiv.symm s) (b := SSet.yonedaEquiv.symm z ≫ X.deg₀)
        (isHomotopic_iff_π₀.2 (by simpa [SSet.yonedaEquiv_comp] using hz))
      exact ⟨s', _, hs', (hss'.symm.postcomp _).trans
        (isHomotopic_iff_π₀.2 (by simpa [SSet.yonedaEquiv_comp] using hs))⟩
    obtain ⟨s', z', h, h'⟩ := key s z 2 hs hz
    obtain ⟨t', y', k, k'⟩ := key t y 0 ht hy
    exact ⟨hX.hasLeftInverse_of_isHomotopic ⟨s', z', rfl, h⟩ h',
      hX.hasRightInverse_of_isHomotopic ⟨t', y', rfl, k⟩ k'⟩
  · rintro ⟨⟨s, z, hs, hz⟩, t, y, ht, hy⟩
    have e : ∀ {P Q : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ P) (d : P ⟶ Q) {g} (_ : s ≫ d = g),
        SSet.π₀.mk (d.app _ (SSet.yonedaEquiv s)) = SSet.π₀.mk (SSet.yonedaEquiv g) :=
      fun s d g h ↦ congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp s d).symm.trans (congrArg _ h))
    exact ⟨⟨SSet.yonedaEquiv s, SSet.yonedaEquiv z, e s _ hs,
        (e s _ hz).trans (e z _ rfl).symm⟩,
      SSet.yonedaEquiv t, SSet.yonedaEquiv y, e t _ ht, (e t _ hy).trans (e y _ rfl).symm⟩

end IsStrictSegal

/-- The edges out of a point. -/
noncomputable abbrev edgesFrom (X : SimplicialSpace.{u}) (y : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌) :
    SSet.{u} :=
  pullback (X.face₁ 1) y

/-- The triangles on a first edge. -/
noncomputable abbrev trianglesOn (f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) : SSet.{u} :=
  pullback (X.face₂ 2) f

variable {f : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌} {x y : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌}

/-- The second edge of a triangle on a first edge. -/
noncomputable def trianglesSecond (hy : f ≫ X.face₁ 0 = y) :
    trianglesOn f ⟶ X.edgesFrom y :=
  pullback.lift (pullback.fst _ _ ≫ X.face₂ 0) (pullback.snd _ _)
    (by rw [Category.assoc, ← δ_two_δ_zero, pullback.condition_assoc, hy])

/-- The long edge of a triangle on a first edge. -/
noncomputable def trianglesLong (hx : f ≫ X.face₁ 1 = x) :
    trianglesOn f ⟶ X.edgesFrom x :=
  pullback.lift (pullback.fst _ _ ≫ X.face₂ 1) (pullback.snd _ _)
    (by rw [Category.assoc, ← δ_two_δ_one, pullback.condition_assoc, hx])

namespace IsStrictSegal

variable (hX : X.IsStrictSegal)
include hX

/-- The second edge determines a triangle on a first edge up to a contractible choice. -/
theorem rlp_trianglesSecond (hy : f ≫ X.face₁ 0 = y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (trianglesSecond hy) := by
  intro A B' i hi
  refine ⟨fun {u v} w ↦ ?_⟩
  have w₁ : u ≫ pullback.fst _ _ ≫ X.face₂ 0 = i ≫ v ≫ pullback.fst _ _ := by
    simpa [trianglesSecond] using w.w =≫ pullback.fst _ _
  have w₂ : u ≫ pullback.snd _ _ = i ≫ v ≫ pullback.snd _ _ := by
    simpa [trianglesSecond] using w.w =≫ pullback.snd _ _
  obtain ⟨l, hl, hl₂, hl₀⟩ := exists_lift_pullback hX.triangle hi
    (a := v ≫ pullback.snd _ _ ≫ f) (b := v ≫ pullback.fst _ _) (u := u ≫ pullback.fst _ _)
    (by simp only [Category.assoc, hy, pullback.condition])
    (by rw [Category.assoc, pullback.condition, reassoc_of% w₂]) (by simpa using w₁)
  exact CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ pullback.snd _ _) (by simpa using hl₂),
    pullback.hom_ext (by simpa using hl) (by simpa using w₂.symm),
    pullback.hom_ext (by simpa [trianglesSecond] using hl₀) (by simp [trianglesSecond])⟩

/-- The long edge of the triangles on a first edge is a fibration. -/
theorem fibration_trianglesLong (hx : f ≫ X.face₁ 1 = x) :
    Fibration (trianglesLong hx) := by
  rw [fibration_iff]
  intro A B' i hi
  refine ⟨fun {u v} w ↦ ?_⟩
  have w₁ : u ≫ pullback.fst _ _ ≫ X.face₂ 1 = i ≫ v ≫ pullback.fst _ _ := by
    simpa [trianglesLong] using w.w =≫ pullback.fst _ _
  have w₂ : u ≫ pullback.snd _ _ = i ≫ v ≫ pullback.snd _ _ := by
    simpa [trianglesLong] using w.w =≫ pullback.snd _ _
  obtain ⟨l, hl, hl₂, hl₁⟩ := exists_lift_pullback hX.horn₀ hi
    (a := v ≫ pullback.snd _ _ ≫ f) (b := v ≫ pullback.fst _ _) (u := u ≫ pullback.fst _ _)
    (by simp only [Category.assoc, hx, pullback.condition])
    (by rw [Category.assoc, pullback.condition, reassoc_of% w₂]) (by simpa using w₁)
  exact CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ pullback.snd _ _) (by simpa using hl₂),
    pullback.hom_ext (by simpa using hl) (by simpa using w₂.symm),
    pullback.hom_ext (by simpa [trianglesLong] using hl₁) (by simp [trianglesLong])⟩

/-- A section of the second edge of triangles on a first edge. -/
theorem exists_trianglesSection (hy : f ≫ X.face₁ 0 = y) :
    ∃ s : X.edgesFrom y ⟶ trianglesOn f, s ≫ trianglesSecond hy = 𝟙 _ := by
  have := hX.rlp_trianglesSecond hy (⊥ : (X.edgesFrom y).Subcomplex).ι
    (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to (trianglesOn f))
      (⊥ : (X.edgesFrom y).Subcomplex).ι (trianglesSecond hy) (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- Composition with an edge, as a map between the edges out of its ends. -/
noncomputable def compose (hy : f ≫ X.face₁ 0 = y) (hx : f ≫ X.face₁ 1 = x) :
    X.edgesFrom y ⟶ X.edgesFrom x :=
  (hX.exists_trianglesSection hy).choose ≫ trianglesLong hx

/-- The long edge is composition of the second edge with the first, up to homotopy. -/
theorem isHomotopic_trianglesLong (hy : f ≫ X.face₁ 0 = y)
    (hx : f ≫ X.face₁ 1 = x) :
    IsHomotopic (trianglesLong hx) (trianglesSecond hy ≫ hX.compose hy hx) := by
  have h : IsHomotopic (𝟙 _)
      (trianglesSecond hy ≫ (hX.exists_trianglesSection hy).choose) :=
    isHomotopic_of_rlp (hX.rlp_trianglesSecond hy)
      (by simp [(hX.exists_trianglesSection hy).choose_spec])
  simpa [compose] using h.postcomp (trianglesLong hx)

/-- Composition with two edges forming an exact triangle over an identity is homotopic to the
identity. -/
theorem isHomotopic_compose_compose (τ : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌)
    {g h : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌} {z b : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌}
    (hg : τ ≫ X.face₂ 2 = g) (hh : τ ≫ X.face₂ 0 = h)
    (hz : τ ≫ X.face₂ 1 = z ≫ X.deg₀)
    (hhy : h ≫ X.face₁ 0 = z) (hhx : h ≫ X.face₁ 1 = b)
    (hgy : g ≫ X.face₁ 0 = b) (hgx : g ≫ X.face₁ 1 = z) :
    IsHomotopic (hX.compose hhy hhx ≫ hX.compose hgy hgx) (𝟙 _) := by
  have hk : (pullback.fst (X.face₁ 1) z ≫ X.deg₁ 0) ≫ X.face₂ 2 =
      pullback.snd _ _ ≫ z ≫ X.deg₀ := by
    rw [Category.assoc, show X.deg₁ 0 ≫ X.face₂ 2 =
      X.face₁ 1 ≫ X.deg₀ from X.δ_comp_σ_of_gt (i := (1 : Fin 2))
        (j := (0 : Fin 1)) (by decide), pullback.condition_assoc]
  obtain ⟨σ, -, hσ₃, hσ₁⟩ := exists_lift_pullback hX.tetrahedron
    (i := (⊥ : (X.edgesFrom z).Subcomplex).ι) (inferInstanceAs (Mono _))
    (u := SSet.Subcomplex.isInitialBot.to _) (a := pullback.snd _ _ ≫ τ)
    (b := pullback.fst _ _ ≫ X.deg₁ 0)
    (by rw [hk, Category.assoc, hz]) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have d₀₂ : X.face₃ 0 ≫ X.face₂ 2 = X.face₃ 3 ≫ X.face₂ 0 :=
    (X.δ_comp_δ (i := (0 : Fin 3)) (j := 2) (by decide)).symm
  have d₀₀ : X.face₃ 0 ≫ X.face₂ 0 = X.face₃ 1 ≫ X.face₂ 0 :=
    (X.δ_comp_δ (i := (0 : Fin 3)) (j := 0) le_rfl).symm
  have d₂₂ : X.face₃ 2 ≫ X.face₂ 2 = X.face₃ 3 ≫ X.face₂ 2 :=
    (X.δ_comp_δ (i := (2 : Fin 3)) (j := 2) le_rfl).symm
  have d₂₀ : X.face₃ 2 ≫ X.face₂ 0 = X.face₃ 0 ≫ X.face₂ 1 :=
    X.δ_comp_δ (i := (0 : Fin 3)) (j := 1) (by decide)
  have d₂₁ : X.face₃ 2 ≫ X.face₂ 1 = X.face₃ 1 ≫ X.face₂ 1 :=
    X.δ_comp_δ (i := (1 : Fin 3)) (j := 1) le_rfl
  let m : X.edgesFrom z ⟶ trianglesOn h :=
    pullback.lift (σ ≫ X.face₃ 0) (pullback.snd _ _)
      (by rw [Category.assoc, d₀₂, reassoc_of% hσ₃, hh])
  let m' : X.edgesFrom z ⟶ trianglesOn g :=
    pullback.lift (σ ≫ X.face₃ 2) (pullback.snd _ _)
      (by rw [Category.assoc, d₂₂, reassoc_of% hσ₃, hg])
  have hm : m ≫ trianglesSecond hhy = 𝟙 _ := pullback.hom_ext (by
    simp only [m, trianglesSecond, Category.assoc, Category.id_comp, pullback.lift_fst,
      pullback.lift_fst_assoc, d₀₀, reassoc_of% hσ₁]
    rw [show X.deg₁ 0 ≫ X.face₂ 0 = 𝟙 _ from X.δ_comp_σ_self (i := (0 : Fin 2)),
      Category.comp_id]) (by simp [m, trianglesSecond])
  have hm' : m' ≫ trianglesSecond hgy = m ≫ trianglesLong hhx := pullback.hom_ext
    (by simp only [m, m', trianglesSecond, trianglesLong, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, d₂₀]) (by simp [m, m', trianglesSecond, trianglesLong])
  have hm'' : m' ≫ trianglesLong hgx = 𝟙 _ := pullback.hom_ext (by
    simp only [m', trianglesLong, Category.assoc, Category.id_comp, pullback.lift_fst,
      pullback.lift_fst_assoc, d₂₁, reassoc_of% hσ₁]
    rw [show X.deg₁ 0 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := (0 : Fin 2)),
      Category.comp_id]) (by simp [m', trianglesLong])
  have h₁ := (hX.isHomotopic_trianglesLong hhy hhx).precomp m
  rw [reassoc_of% hm] at h₁
  have h₂ := (hX.isHomotopic_trianglesLong hgy hgx).precomp m'
  rw [hm'', reassoc_of% hm'] at h₂
  have h₃ := h₁.symm.postcomp (hX.compose hgy hgx)
  rw [Category.assoc] at h₃
  exact h₃.trans h₂.symm

/-- Composition with an invertible edge has a two-sided homotopy inverse, which may be taken to be
composition with any left inverse of it. -/
theorem isHomotopic_compose_inverse {g : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌}
    (s : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌) (hs : s ≫ X.face₂ 2 = f)
    (hsg : s ≫ X.face₂ 0 = g)
    (hsx : s ≫ X.face₂ 1 = x ≫ X.deg₀) (hf : HasRightInverse f)
    (hy : f ≫ X.face₁ 0 = y) (hx : f ≫ X.face₁ 1 = x)
    (hgy : g ≫ X.face₁ 0 = x) (hgx : g ≫ X.face₁ 1 = y) :
    IsHomotopic (hX.compose hy hx ≫ hX.compose hgy hgx) (𝟙 _) ∧
      IsHomotopic (hX.compose hgy hgx ≫ hX.compose hy hx) (𝟙 _) := by
  have hgf := hX.isHomotopic_compose_compose s hs hsg hsx hgy hgx hy hx
  obtain ⟨t, z, ht, htz⟩ := hf
  have hzy : z = y := by
    have := htz =≫ X.face₁ 0
    rwa [Category.assoc, δ_one_δ_zero, reassoc_of% ht, hy, Category.assoc, σ_δ_zero,
      Category.comp_id, eq_comm] at this
  subst hzy
  have hty : (t ≫ X.face₂ 2) ≫ X.face₁ 0 = x := by
    rw [Category.assoc, δ_two_δ_zero, reassoc_of% ht, hx]
  have htx : (t ≫ X.face₂ 2) ≫ X.face₁ 1 = z := by
    rw [Category.assoc, δ_two_δ_one, reassoc_of% htz, σ_δ_one, Category.comp_id]
  have hfh := hX.isHomotopic_compose_compose t rfl ht htz hy hx hty htx
  refine ⟨?_, hgf⟩
  -- the left inverse agrees with the right inverse
  have h₁ := hgf.postcomp (hX.compose hty htx)
  have h₂ := hfh.precomp (hX.compose hgy hgx)
  rw [Category.id_comp, Category.assoc] at h₁
  rw [Category.comp_id] at h₂
  exact (((h₁.symm.trans h₂).symm.precomp (hX.compose hy hx)).trans hfh)

/-- Triangles on an invertible first edge are determined by their long edge up to a contractible
choice. -/
theorem rlp_trianglesLong (hl : HasLeftInverse f) (hr : HasRightInverse f)
    (hx : f ≫ X.face₁ 1 = x) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (trianglesLong hx) := by
  have := hX.kanComplex
  obtain ⟨s, z, hs, hz⟩ := hl
  have hzx : z = x := by
    have := hz =≫ X.face₁ 1
    rwa [Category.assoc, ← δ_two_δ_one, reassoc_of% hs, hx, Category.assoc, σ_δ_one,
      Category.comp_id, eq_comm] at this
  subst hzx
  have hgy : (s ≫ X.face₂ 0) ≫ X.face₁ 0 = z := by
    rw [Category.assoc, ← δ_one_δ_zero, reassoc_of% hz, σ_δ_zero, Category.comp_id]
  have hgx : (s ≫ X.face₂ 0) ≫ X.face₁ 1 = f ≫ X.face₁ 0 := by
    rw [Category.assoc, ← δ_two_δ_zero, reassoc_of% hs]
  obtain ⟨h₁, h₂⟩ := hX.isHomotopic_compose_inverse s hs rfl hz hr rfl hx hgy hgx
  have hC := IsWeakEquivalence.of_isHomotopic h₁ h₂
  have hw := ((IsWeakEquivalence.of_rlp (hX.rlp_trianglesSecond rfl)).comp hC).congr_isHomotopic
    (hX.isHomotopic_trianglesLong rfl hx).symm
  have := hX.fibration_trianglesLong hx
  have : SSet.KanComplex (X.edgesFrom z) := by
    have := hX.fibration_edge 1
    have := fibration_pullback_snd (X.face₁ 1) z
    have := kanComplex_point
    exact isFibrant_of_fibration (pullback.snd (X.face₁ 1) z)
  exact hw.rlp_of_fibration

/-- A left inverse of an invertible edge is invertible. -/
theorem inverse_invertible {s : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌} (hs : s ≫ X.face₂ 2 = f)
    (hsx : s ≫ X.face₂ 1 = x ≫ X.deg₀) (hf : HasRightInverse f) :
    HasLeftInverse (s ≫ X.face₂ 0) ∧ HasRightInverse (s ≫ X.face₂ 0) := by
  have := hX.kanComplex
  refine ⟨?_, s, x, rfl, hsx⟩
  let g := s ≫ X.face₂ 0
  have hgy : g ≫ X.face₁ 0 = x := by
    rw [Category.assoc, ← δ_one_δ_zero, reassoc_of% hsx, σ_δ_zero, Category.comp_id]
  have hgx : g ≫ X.face₁ 1 = f ≫ X.face₁ 0 := by
    rw [Category.assoc, ← δ_two_δ_zero, reassoc_of% hs]
  have hx : f ≫ X.face₁ 1 = x := by
    rw [← hs, Category.assoc, δ_two_δ_one, reassoc_of% hsx, σ_δ_one, Category.comp_id]
  obtain ⟨h₁, h₂⟩ := hX.isHomotopic_compose_inverse s hs rfl hsx hf rfl hx hgy hgx
  have hw := ((IsWeakEquivalence.of_rlp (hX.rlp_trianglesSecond hgy)).comp
    (IsWeakEquivalence.of_isHomotopic h₂ h₁)).congr_isHomotopic
      (hX.isHomotopic_trianglesLong hgy hgx).symm
  have := hX.fibration_trianglesLong hgx
  have : SSet.KanComplex (X.edgesFrom (f ≫ X.face₁ 0)) := by
    have := hX.fibration_edge 1
    have := fibration_pullback_snd (X.face₁ 1) (f ≫ X.face₁ 0)
    have := kanComplex_point
    exact isFibrant_of_fibration (pullback.snd (X.face₁ 1) (f ≫ X.face₁ 0))
  let e : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom (f ≫ X.face₁ 0) :=
    pullback.lift ((f ≫ X.face₁ 0) ≫ X.deg₀) (𝟙 _)
      (by simp [σ_δ_one])
  have := hw.rlp_of_fibration (⊥ : SSet.Subcomplex Δ[0]).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to (trianglesOn g))
      (⊥ : SSet.Subcomplex Δ[0]).ι (trianglesLong hgx) e :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨sq.lift ≫ pullback.fst _ _, f ≫ X.face₁ 0, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (sq.lift ≫ _) (𝟙 _), Category.id_comp]
  · have h := sq.fac_right =≫ pullback.fst _ _
    simp only [trianglesLong, e, Category.assoc, pullback.lift_fst] at h
    exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

/-- A right inverse of an invertible edge which has a left inverse is invertible. -/
theorem hasRightInverse_of_inverse {s : (Δ[0] : SSet.{u}) ⟶ X _⦋2⦌}
    (hs : s ≫ X.face₂ 2 = f) (hsx : s ≫ X.face₂ 1 = x ≫ X.deg₀)
    (hg : HasLeftInverse (s ≫ X.face₂ 0)) : HasRightInverse f := by
  have := hX.kanComplex
  have := hX.fibration_composite
  obtain ⟨s', y, hs', hy'⟩ := hg
  have hgy : (s ≫ X.face₂ 0) ≫ X.face₁ 0 = x := by
    rw [Category.assoc, ← δ_one_δ_zero, reassoc_of% hsx, σ_δ_zero, Category.comp_id]
  have hgx : (s ≫ X.face₂ 0) ≫ X.face₁ 1 = y := by
    rw [← hs', Category.assoc, δ_two_δ_one, reassoc_of% hy', σ_δ_one, Category.comp_id]
  have hy : f ≫ X.face₁ 0 = y := by
    rw [← hs, Category.assoc, δ_two_δ_zero, ← hgx, Category.assoc]
  have hx : f ≫ X.face₁ 1 = x := by
    rw [← hs, Category.assoc, δ_two_δ_one, reassoc_of% hsx, σ_δ_one, Category.comp_id]
  have hky : (s' ≫ X.face₂ 0) ≫ X.face₁ 0 = y := by
    rw [Category.assoc, ← δ_one_δ_zero, reassoc_of% hy', σ_δ_zero, Category.comp_id]
  have hkx : (s' ≫ X.face₂ 0) ≫ X.face₁ 1 = x := by
    rw [Category.assoc, ← δ_two_δ_zero, reassoc_of% hs', ← Category.assoc, hgy]
  obtain ⟨h₁, h₂⟩ := hX.isHomotopic_compose_inverse s' hs' rfl hy' ⟨s, x, rfl, hsx⟩ hgy hgx
    hky hkx
  -- composition with `f` is the inverse of composition with `g`
  have hgf := hX.isHomotopic_compose_compose s hs rfl hsx hgy hgx hy hx
  have hfg : IsHomotopic (hX.compose hy hx ≫ hX.compose hgy hgx) (𝟙 _) := by
    have a₁ := hgf.precomp (hX.compose hky hkx)
    have a₂ := h₂.postcomp (hX.compose hy hx)
    rw [Category.comp_id] at a₁
    rw [Category.id_comp, Category.assoc] at a₂
    exact ((a₂.symm.trans a₁).postcomp _).trans h₂
  let e : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom y :=
    pullback.lift (y ≫ X.deg₀) (𝟙 _) (by simp [σ_δ_one])
  let φ : (Δ[0] : SSet.{u}) ⟶ X.edgesFrom x := pullback.lift f (𝟙 _) (by simp [hx])
  have hf₁ : IsHomotopic φ (e ≫ hX.compose hy hx) := by
    have h := (hX.isHomotopic_trianglesLong hy hx).precomp
      (pullback.lift (f ≫ X.deg₁ 1) (𝟙 _) (by
        rw [Category.assoc, show X.deg₁ 1 ≫ X.face₂ 2 = 𝟙 _ from
          X.δ_comp_σ_succ (i := (1 : Fin 2)), Category.comp_id, Category.id_comp]))
    convert h using 1
    · refine pullback.hom_ext ?_ (by simp [φ, trianglesLong])
      simp only [φ, trianglesLong, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [show X.deg₁ 1 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_self (i := (1 : Fin 2)),
        Category.comp_id]
    · rw [← Category.assoc]
      congr 1
      refine pullback.hom_ext ?_ (by simp [e, trianglesSecond])
      simp only [e, trianglesSecond, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [show X.deg₁ 1 ≫ X.face₂ 0 = X.face₁ 0 ≫ X.deg₀ from
        X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl, reassoc_of% hy]
  have : SSet.KanComplex (X.edgesFrom y) := by
    have := hX.fibration_edge 1
    have := fibration_pullback_snd (X.face₁ 1) y
    have := kanComplex_point
    exact isFibrant_of_fibration (pullback.snd (X.face₁ 1) y)
  have hfun := hfg.precomp e
  rw [Category.comp_id, ← Category.assoc] at hfun
  have key : IsHomotopic (φ ≫ hX.compose hgy hgx) e := (hf₁.postcomp _).trans hfun
  let u := φ ≫ (hX.exists_trianglesSection hgy).choose
  obtain ⟨t, ht, htt⟩ := exists_lift_of_isHomotopic (X.face₂ 1) (u ≫ pullback.fst _ _)
    (b := y ≫ X.deg₀)
    (by simpa [u, compose, trianglesLong, e] using key.postcomp (pullback.fst _ _))
  refine hX.hasRightInverse_of_isHomotopic ⟨t, y, rfl, ht⟩ ?_
  refine (htt.symm.postcomp _).trans (.of_eq ?_)
  have h := φ ≫= (hX.exists_trianglesSection hgy).choose_spec =≫ pullback.fst _ _
  simpa [u, φ, trianglesSecond] using h

end IsStrictSegal

/-- The degenerate triangle on a point, as a triangle whose long edge is an identity. -/
noncomputable def toRetractions (X : SimplicialSpace.{u}) : X _⦋0⦌ ⟶ X.retractions :=
  pullback.lift (X.deg₀ ≫ X.deg₁ 0) (𝟙 _) (by
    rw [Category.assoc, show X.deg₁ 0 ≫ X.face₂ 1 = 𝟙 _ from
      X.δ_comp_σ_succ (i := (0 : Fin 2)), Category.comp_id, Category.id_comp])

/-- The degenerate edge is both the first and the second edge of the degenerate triangle. -/
theorem toRetractions_edge (X : SimplicialSpace.{u}) :
    X.toRetractions ≫ X.retractionEdge = X.deg₀ ∧
      X.toRetractions ≫ X.retractionInverse = X.deg₀ := by
  constructor <;>
    simp only [toRetractions, retractionEdge, retractionInverse, pullback.lift_fst_assoc,
      Category.assoc]
  · rw [show X.deg₁ 0 ≫ X.face₂ 2 = X.face₁ 1 ≫ X.deg₀ from
      X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide), ← Category.assoc,
      σ_δ_one, Category.id_comp]
  · rw [show X.deg₁ 0 ≫ X.face₂ 0 = 𝟙 _ from
      X.δ_comp_σ_self (i := (0 : Fin 2)), Category.comp_id]

/-- The degenerate chain on a point. -/
noncomputable def toInvertibleChains (X : SimplicialSpace.{u}) : X _⦋0⦌ ⟶ X.invertibleChains :=
  pullback.lift X.toRetractions X.toRetractions
    (X.toRetractions_edge.2.trans X.toRetractions_edge.1.symm)

namespace IsStrictSegal

variable (hX : X.IsStrictSegal)
include hX

/-- The triangles with long edge an identity on one invertible first edge form a contractible
space. -/
theorem rlp_retractionFibre (f₀ : (Δ[0] : SSet.{u}) ⟶ X _⦋1⦌) (hl : HasLeftInverse f₀)
    (hr : HasRightInverse f₀) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd X.retractionEdge f₀) := by
  intro A' B' j hj
  refine ⟨fun {p q} e ↦ ?_⟩
  have := hX.rlp_trianglesLong hl hr rfl j hj
  let p' : A' ⟶ trianglesOn f₀ :=
    pullback.lift (p ≫ pullback.fst _ _ ≫ pullback.fst _ _) (p ≫ pullback.snd _ _)
      (by simpa [Category.assoc] using p ≫= pullback.condition (f := X.retractionEdge) (g := f₀))
  let b : B' ⟶ X.edgesFrom (f₀ ≫ X.face₁ 1) :=
    pullback.lift (q ≫ (f₀ ≫ X.face₁ 1) ≫ X.deg₀) q
      (by simp [σ_δ_one])
  have hz : (p ≫ pullback.fst _ _) ≫ pullback.snd _ _ =
      j ≫ q ≫ f₀ ≫ X.face₁ 1 := by
    have h₁ := (p ≫= pullback.condition (f := X.retractionEdge) (g := f₀)) =≫ X.face₁ 1
    simp only [Category.assoc, δ_two_δ_one, pullback.condition_assoc, σ_δ_one,
      Category.comp_id] at h₁
    rw [Category.assoc, h₁, reassoc_of% e.w]
  have sq : CommSq p' j (trianglesLong (f := f₀) rfl) b := ⟨pullback.hom_ext
    (by
      simp only [p', b, trianglesLong, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.condition]
      simpa [Category.assoc] using hz =≫ X.deg₀)
    (by simpa [p', b, trianglesLong] using e.w)⟩
  have fr : sq.lift ≫ pullback.snd _ _ = q := by
    have h := sq.fac_right =≫ pullback.snd _ _
    simp only [b, trianglesLong, Category.assoc, pullback.lift_snd] at h
    exact h
  have fl : sq.lift ≫ pullback.fst _ _ ≫ X.face₂ 1 =
      q ≫ (f₀ ≫ X.face₁ 1) ≫ X.deg₀ := by
    have h := sq.fac_right =≫ pullback.fst _ _
    simp only [b, trianglesLong, Category.assoc, pullback.lift_fst] at h
    exact h
  refine CommSq.HasLift.mk' ⟨pullback.lift
    (pullback.lift (sq.lift ≫ pullback.fst _ _) (q ≫ f₀ ≫ X.face₁ 1)
      (by simpa using fl)) q (by simp [retractionEdge, pullback.condition, reassoc_of% fr]),
    pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_, by simp⟩
  · simp [p']
  · simpa using hz.symm
  · simpa using e.w.symm

/-- Over the invertible edges, the triangles with long edge an identity form a trivial
fibration. -/
theorem exists_lift_retractions {m : ℕ} {A : SSet.{u}} {i : A ⟶ Δ[m]} [Mono i]
    (u : A ⟶ X.retractions) (v : (Δ[m] : SSet.{u}) ⟶ X _⦋1⦌)
    (w : u ≫ X.retractionEdge = i ≫ v)
    (hv : ∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[m],
      HasLeftInverse (a ≫ v) ∧ HasRightInverse (a ≫ v)) :
    ∃ l, i ≫ l = u ∧ l ≫ X.retractionEdge = v := by
  have : Fibration X.retractionEdge := by
    rw [fibration_iff]
    intro A' B' i' hi'
    refine ⟨fun {u v} w ↦ ?_⟩
    have hz : u ≫ pullback.snd _ _ = i' ≫ v ≫ X.face₁ 1 := by
      rw [← reassoc_of% w.w, δ_two_δ_one, pullback.condition_assoc, σ_δ_one, Category.comp_id]
    obtain ⟨l, hl, hl₂, hl₁⟩ := exists_lift_pullback hX.horn₀ hi'
      (a := v) (b := v ≫ X.face₁ 1 ≫ X.deg₀)
      (u := u ≫ pullback.fst _ _) (by simp only [Category.assoc, σ_δ_one, Category.comp_id])
      (by simpa using w.w) (by rw [← reassoc_of% hz, Category.assoc, pullback.condition])
    exact CommSq.HasLift.mk' ⟨pullback.lift l (v ≫ X.face₁ 1) (by simpa using hl₁),
      pullback.hom_ext (by simpa using hl) (by simpa using hz.symm), by simpa using hl₂⟩
  exact exists_lift_of_fibre u v w (hX.rlp_retractionFibre _ (hv _).1 (hv _).2)

/-- The second edge of a triangle over an invertible edge with long edge an identity is
invertible. -/
theorem retractionInverse_invertible (a : (Δ[0] : SSet.{u}) ⟶ X.retractions)
    (ha : HasRightInverse (a ≫ X.retractionEdge)) :
    HasLeftInverse (a ≫ X.retractionInverse) ∧ HasRightInverse (a ≫ X.retractionInverse) := by
  have h := hX.inverse_invertible (f := a ≫ X.retractionEdge) (x := a ≫ pullback.snd _ _)
    (s := a ≫ pullback.fst _ _) (by simp) (by simp [pullback.condition]) ha
  simpa using h

/-- The first edge of a chain is invertible. -/
theorem chainEdge_invertible (a : (Δ[0] : SSet.{u}) ⟶ X.invertibleChains) :
    HasLeftInverse (a ≫ X.chainEdge) ∧ HasRightInverse (a ≫ X.chainEdge) := by
  let s := a ≫ pullback.fst X.retractionInverse X.retractionEdge ≫ pullback.fst _ _
  let x := a ≫ pullback.fst X.retractionInverse X.retractionEdge ≫ pullback.snd _ _
  have hs : s ≫ X.face₂ 2 = a ≫ X.chainEdge := by simp [s]
  have hsx : s ≫ X.face₂ 1 = x ≫ X.deg₀ := by
    simp [s, x, pullback.condition]
  refine ⟨⟨s, x, hs, hsx⟩, hX.hasRightInverse_of_inverse hs hsx
    ⟨a ≫ pullback.snd _ _ ≫ pullback.fst _ _, a ≫ pullback.snd _ _ ≫ pullback.snd _ _, ?_, ?_⟩⟩
  · simpa [s] using (a ≫= pullback.condition (f := X.retractionInverse)
      (g := X.retractionEdge)).symm
  · simp [pullback.condition]

/-- A map all whose points are invertible edges, as a map into the space of invertible edges. -/
theorem mem_invertibleEdges {A : SSet.{u}} (u : A ⟶ X _⦋1⦌)
    (hu : ∀ a : (Δ[0] : SSet.{u}) ⟶ A, HasLeftInverse (a ≫ u) ∧ HasRightInverse (a ≫ u))
    (x : A _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) ∈
      {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f} :=
  ⟨_, rfl, by
    have := (hX.isInvertibleEdge_iff _).2 (hu (SSet.yonedaEquiv.symm x))
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this⟩

/-- The chains form a trivial fibration over the invertible edges. -/
theorem exists_rlp_invertibleChains :
    ∃ p : X.invertibleChains ⟶ X.invertibleEdges,
      p ≫ X.invertibleEdges.ι = X.chainEdge ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  have := hX.kanComplex
  let p : X.invertibleChains ⟶ X.invertibleEdges :=
    componentsLift _ X.chainEdge (hX.mem_invertibleEdges _ hX.chainEdge_invertible)
  refine ⟨p, rfl, ?_⟩
  suffices key : ∀ m, HasLiftingProperty (∂Δ[m] : SSet.Subcomplex Δ[m]).ι p by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact key m
  intro m
  refine ⟨fun {u v} w ↦ ?_⟩
  have hv : ∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[m], HasLeftInverse (a ≫ v ≫ X.invertibleEdges.ι) ∧
      HasRightInverse (a ≫ v ≫ X.invertibleEdges.ι) := fun a ↦ by
    obtain ⟨g, hg, hg'⟩ := π₀_mk_mem_of_componentsSubcomplex _ (SSet.yonedaEquiv (a ≫ v))
    have e : IsHomotopic (SSet.yonedaEquiv.symm g) (a ≫ v ≫ X.invertibleEdges.ι) :=
      isHomotopic_iff_π₀.2 (by
        rw [Equiv.apply_symm_apply, hg, ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl)
    obtain ⟨hl, hr⟩ := (hX.isInvertibleEdge_iff (SSet.yonedaEquiv.symm g)).1
      (by rwa [Equiv.apply_symm_apply])
    exact ⟨hX.hasLeftInverse_of_isHomotopic hl e, hX.hasRightInverse_of_isHomotopic hr e⟩
  have w' : u ≫ X.chainEdge = ∂Δ[m].ι ≫ v ≫ X.invertibleEdges.ι :=
    (Category.assoc _ _ _).symm.trans ((w.w =≫ X.invertibleEdges.ι).trans (Category.assoc _ _ _))
  obtain ⟨l₁, hl₁, hl₁'⟩ := hX.exists_lift_retractions (u ≫ pullback.fst _ _)
    (v ≫ X.invertibleEdges.ι) (by simpa using w') hv
  obtain ⟨l₂, hl₂, hl₂'⟩ := hX.exists_lift_retractions (i := ∂Δ[m].ι)
    (u ≫ pullback.snd _ _) (l₁ ≫ X.retractionInverse)
    (by
      rw [reassoc_of% hl₁, Category.assoc]
      exact congrArg (u ≫ ·) pullback.condition.symm)
    (fun a ↦ by
      have := hX.retractionInverse_invertible (a ≫ l₁)
        (by rw [Category.assoc, hl₁']; exact (hv a).2)
      rwa [Category.assoc] at this)
  refine CommSq.HasLift.mk' ⟨pullback.lift l₁ l₂ hl₂'.symm,
    pullback.hom_ext (by simpa using hl₁) (by simpa using hl₂), ?_⟩
  rw [← cancel_mono X.invertibleEdges.ι, Category.assoc]
  exact (pullback.lift_fst_assoc _ _ _ _).trans hl₁'

/-- A fibrant Segal space is complete exactly when the degenerate chains form a weak
equivalence. -/
theorem isWeakEquivalence_toInvertibleEdges_iff :
    IsWeakEquivalence X.toInvertibleEdges ↔ IsWeakEquivalence X.toInvertibleChains := by
  obtain ⟨p, hp, hp'⟩ := hX.exists_rlp_invertibleChains
  have h : X.toInvertibleEdges = X.toInvertibleChains ≫ p := by
    rw [← cancel_mono X.invertibleEdges.ι, Category.assoc, hp]
    exact ((pullback.lift_fst_assoc _ _ _ _).trans X.toRetractions_edge.1).symm
  rw [h, IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hp')]

end IsStrictSegal

end SimplicialSpace

end Canon
