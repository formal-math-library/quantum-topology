/-
Laws of the exact sequences of glued pairs of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Interchange
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Maps
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairGluing

/-!
# Extensions by zero in glued pairs of spaces

The extension by zero of cochains is natural and transitive.  So the products that it defines in
determinant lines are natural and associative, and those of four pieces can be exchanged.

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.isProduct_map_iff`
* `StatementNotions.OpenModuli.IsPairGluing.assoc`
* `StatementNotions.OpenModuli.IsPairGluing.interchange`
-/

open Set Topology DetCohomology Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The zero map of complexes. -/
instance {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
    [AddCommGroup N₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁} : Zero (Square d d') :=
  ⟨⟨0, 0, fun _ => map_zero d'⟩⟩

section Squares

variable {M₀ M₁ N₀ N₁ P₀ P₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁}
  {d'' : P₀ →ₗ[ℤ] P₁}

theorem square_zero_comp (φ : Square d' d'') : (0 : Square d d').comp φ = 0 :=
  square_ext' (fun _ => map_zero φ.φ₀) fun _ => map_zero φ.φ₁

theorem square_comp_zero (φ : Square d d') : φ.comp (0 : Square d' d'') = 0 := rfl

variable {S T U : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U] {A : Set S}
  {B : Set T} {C : Set U}

theorem relRestrict_comp (g : C(T, U)) (f : C(S, T)) (hg : MapsTo g B C) (hf : MapsTo f A B) :
    (relRestrict g hg).comp (relRestrict f hf) = relRestrict (g.comp f) (hg.comp hf) := rfl

theorem relRestrict_congr {f g : C(S, T)} (h : ∀ x, f x = g x) (hf : MapsTo f A B)
    (hg : MapsTo g A B) : relRestrict f hf = relRestrict g hg := by
  obtain rfl := ContinuousMap.ext h
  rfl

theorem relRestrict_eq_id {f : C(S, S)} (h : ∀ x, f x = x) (hf : MapsTo f A A) :
    relRestrict f hf = Square.id _ := by
  obtain rfl : f = .id S := ContinuousMap.ext h
  rfl

/-- A homeomorphism of pairs is bijective on cohomology. -/
theorem isQuis_relRestrict {f : C(S, T)} (hf : IsOpenEmbedding f) (hs : Surjective f)
    (h : ∀ x, x ∈ A ↔ f x ∈ B) : (relRestrict f fun x => (h x).1).IsQuis := by
  let e := hf.isEmbedding.toHomeomorphOfSurjective hs
  let g : C(T, S) := ⟨e.symm, e.symm.continuous⟩
  have hf' : MapsTo f A B := fun x => (h x).1
  have hfg : ∀ y, f (g y) = y := e.apply_symm_apply
  have hgf : ∀ x, g (f x) = x := e.symm_apply_apply
  have hg : MapsTo g B A := fun y hy => by
    rw [h, hfg]
    exact hy
  exact isQuis_of_inverse (χ := relRestrict g hg)
    (relRestrict_eq_id (f := f.comp g) hfg (hf'.comp hg))
    (relRestrict_eq_id (f := g.comp f) hgf (hg.comp hf'))

/-- Homeomorphisms of pairs carry orientations forwards. -/
theorem exists_map_relRestrict {f : C(S, T)} (hf : IsOpenEmbedding f) (hs : Surjective f)
    (h : ∀ x, x ∈ A ↔ f x ∈ B) (a : Orientation (relCoboundary A)) :
    ∃ b : Orientation (relCoboundary B), b.map (isQuis_relRestrict hf hs h) = a := by
  let e := hf.isEmbedding.toHomeomorphOfSurjective hs
  let g : C(T, S) := ⟨e.symm, e.symm.continuous⟩
  have hg : ∀ y, y ∈ B ↔ g y ∈ A := fun y => by
    rw [h]
    exact (congrArg (· ∈ B) (e.apply_symm_apply y)).symm.to_iff
  have hg' := isQuis_relRestrict (f := g) e.symm.isOpenEmbedding e.symm.surjective hg
  refine ⟨a.map hg', ?_⟩
  rw [Orientation.map_map]
  exact Orientation.map_eq_self _ (relRestrict_eq_id (f := g.comp f) e.symm_apply_apply
    fun x hx => (hg _).1 ((h x).1 hx)) a

end Squares

namespace IsPairGluing

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)} {M₀ M₁ : Type u}
  [AddCommGroup M₀] [AddCommGroup M₁] {e : M₀ →ₗ[ℤ] M₁}

/-- Maps to the cochains of a glued space are equal if they are so on both pieces. -/
theorem square_ext_of_empty (h : IsPairGluing A B C i j) {D : Set Z}
    {σ τ : Square e (relCoboundary D)}
    (hi : σ.comp (relRestrict i (mapsTo_empty i D)) = τ.comp (relRestrict i (mapsTo_empty i D)))
    (hj : σ.comp (relRestrict j (mapsTo_empty j D)) = τ.comp (relRestrict j (mapsTo_empty j D))) :
    σ = τ := by
  refine square_ext' (fun m => Subtype.ext (funext fun z => ?_)) fun m =>
    relCocycles_ext h.left h.right h.mem_range (fun {x y} p => ?_) fun {x y} p => ?_
  · rcases h.mem_range z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrArg Square.φ₀ hi) m)) x
    · exact congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrArg Square.φ₀ hj) m)) y
  · exact congrFun (congrFun (congrFun (congrArg Subtype.val
      (LinearMap.congr_fun (congrArg Square.φ₁ hi) m)) x) y) p
  · exact congrFun (congrFun (congrFun (congrArg Subtype.val
      (LinearMap.congr_fun (congrArg Square.φ₁ hj) m)) x) y) p

theorem square_ext (h : IsPairGluing A B C i j) {σ τ : Square e (relCoboundary C)}
    (hi : σ.comp (relRestrict i (mapsTo_empty i C)) = τ.comp (relRestrict i (mapsTo_empty i C)))
    (hj : σ.comp (relRestrict j h.mapsTo_right) = τ.comp (relRestrict j h.mapsTo_right)) :
    σ = τ :=
  h.square_ext_of_empty hi (congrArg (Square.comp · (relRestrict (.id Y) (mapsTo_empty _ B))) hj)

/-- The extension by zero restricts to what it extends. -/
theorem extension_left (h : IsPairGluing A B C i j) :
    h.extension.comp (relRestrict i (mapsTo_empty i C)) =
      relRestrict (.id X) (mapsTo_empty (ContinuousMap.id X) A) :=
  square_ext' (fun f => Subtype.ext (funext fun x => h.extension_apply f x)) fun c =>
    Subtype.ext (funext fun _ => funext fun _ => funext fun p => h.extension_map c p)

/-- The extension by zero is zero on the other piece. -/
theorem extension_right (h : IsPairGluing A B C i j) :
    h.extension.comp (relRestrict j h.mapsTo_right) = 0 :=
  square_ext' (fun f => Subtype.ext (funext fun y => h.extend_apply_right f y)) fun c =>
    Subtype.ext (funext fun _ => funext fun _ => funext fun p => h.extension_map_right c p)

section Map

variable {X' Y' Z' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  {A' : Set X'} {B' : Set Y'} {C' : Set Z'} {i' : C(X', Z')} {j' : C(Y', Z')}
  {u : C(X', X)} {v : C(Y', Y)} {w : C(Z', Z)}

/-- The extension by zero is natural. -/
theorem extension_comp (h : IsPairGluing A B C i j) (h' : IsPairGluing A' B' C' i' j')
    (hu : MapsTo u A' A) (hw : MapsTo w C' C) (hi : ∀ x, w (i' x) = i (u x))
    (hj : ∀ y, w (j' y) = j (v y)) :
    h.extension.comp (relRestrict w hw) = (relRestrict u hu).comp h'.extension := by
  have hv : MapsTo v B' B := fun y hy => by
    rw [h.mem_right, ← hj]
    exact hw (h'.mapsTo_right hy)
  refine h'.square_ext ?_ ?_
  · have e₁ : relRestrict (w.comp i') (hw.comp (mapsTo_empty i' C')) =
        relRestrict (i.comp u) ((mapsTo_empty i C).comp (mapsTo_empty u ∅)) :=
      relRestrict_congr hi _ _
    change h.extension.comp (relRestrict (w.comp i') (hw.comp (mapsTo_empty i' C'))) =
      (relRestrict u hu).comp (h'.extension.comp (relRestrict i' (mapsTo_empty i' C')))
    rw [e₁, h'.extension_left]
    exact congrArg (Square.comp · (relRestrict u (mapsTo_empty u ∅))) h.extension_left
  · have e₁ : relRestrict (w.comp j') (hw.comp h'.mapsTo_right) =
        relRestrict (j.comp v) (h.mapsTo_right.comp hv) := relRestrict_congr hj _ _
    change h.extension.comp (relRestrict (w.comp j') (hw.comp h'.mapsTo_right)) =
      (relRestrict u hu).comp (h'.extension.comp (relRestrict j' h'.mapsTo_right))
    rw [e₁, h'.extension_right, square_comp_zero]
    exact (congrArg (Square.comp · (relRestrict v hv)) h.extension_right).trans (square_zero_comp _)

/-- Maps of glued pairs that are bijective on cohomology respect products. -/
theorem isProduct_map_iff (h : IsPairGluing A B C i j) (h' : IsPairGluing A' B' C' i' j')
    {hu : MapsTo u A' A} {hv : MapsTo v B' B} {hw : MapsTo w C' C}
    (hu' : (relRestrict u hu).IsQuis) (hv' : (relRestrict v hv).IsQuis)
    (hw' : (relRestrict w hw).IsQuis) (hi : ∀ x, w (i' x) = i (u x)) (hj : ∀ y, w (j' y) = j (v y))
    (a : Orientation (relCoboundary A)) (b : Orientation (relCoboundary B))
    (c : Orientation (relCoboundary C)) :
    IsProduct h'.extension (relRestrict j' h'.mapsTo_right) (a.map hu').toLine (b.map hv').toLine
        (c.map hw').toLine ↔
      IsProduct h.extension (relRestrict j h.mapsTo_right) a.toLine b.toLine c.toLine := by
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  have := OpenModuli.isProduct_map_iff (ω' := (a.map hu').toLine) (ω'' := (b.map hv').toLine)
    (ω := (c.map hw').toLine) h.isShortExact h'.isShortExact ra rb hu' hw' hv'
    (h.extension_comp h' hu hw hi hj) (relRestrict_congr (f := w.comp j') (g := j.comp v) hj
      (hw.comp h'.mapsTo_right) (h.mapsTo_right.comp hv))
  rw [← this, Orientation.detLineMap_map, Orientation.detLineMap_map, Orientation.detLineMap_map]

end Map

section Assoc

variable {V W T : Type u} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace T]
  {D : Set V} {E : Set W} {F : Set T} {k : C(V, T)} {l : C(Z, T)} {p : C(Y, W)} {q : C(Z, W)}
  {m : C(W, T)} {i₁ : C(X, V)} {j₁ : C(Y, V)}

/-- Products along three pieces are associative. -/
theorem assoc (h₁₂ : IsPairGluing A B D i₁ j₁) (h : IsPairGluing D C F k l)
    (h₂₃ : IsPairGluing B C E p q) (h' : IsPairGluing A E F (k.comp i₁) m)
    (hp : ∀ y, m (p y) = k (j₁ y)) (hq : ∀ z, m (q z) = l z)
    {a : Orientation (relCoboundary A)} {b : Orientation (relCoboundary B)}
    {c : Orientation (relCoboundary C)} {v : Orientation (relCoboundary D)}
    {w : Orientation (relCoboundary E)} {t : Orientation (relCoboundary F)}
    (hv : IsProduct h₁₂.extension (relRestrict j₁ h₁₂.mapsTo_right) a.toLine b.toLine v.toLine)
    (ht : IsProduct h.extension (relRestrict l h.mapsTo_right) v.toLine c.toLine t.toLine)
    (hw : IsProduct h₂₃.extension (relRestrict q h₂₃.mapsTo_right) b.toLine c.toLine w.toLine) :
    IsProduct h'.extension (relRestrict m h'.mapsTo_right) a.toLine w.toLine t.toLine := by
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  obtain ⟨rc⟩ := c.nonempty_res
  have e₁ : h.extension.comp (relRestrict m h'.mapsTo_right) =
      (relRestrict j₁ h₁₂.mapsTo_right).comp h₂₃.extension :=
    h.extension_comp h₂₃ (v := .id Z) h₁₂.mapsTo_right h'.mapsTo_right hp hq
  refine IsProduct.assoc h₁₂.isShortExact h₂₃.isShortExact h.isShortExact h'.isShortExact
    (h'.square_ext ?_ ?_) (relRestrict_congr (f := m.comp q) hq
      (h'.mapsTo_right.comp h₂₃.mapsTo_right) h.mapsTo_right) e₁ ra rb rc hv hw ht
  · rw [h'.extension_left]
    change (h₁₂.extension.comp (h.extension.comp (relRestrict k (mapsTo_empty k F)))).comp
      (relRestrict i₁ (mapsTo_empty i₁ ∅)) = _
    rw [h.extension_left]
    exact h₁₂.extension_left
  · rw [h'.extension_right]
    change h₁₂.extension.comp (h.extension.comp (relRestrict m h'.mapsTo_right)) = 0
    rw [e₁]
    exact (congrArg (Square.comp · h₂₃.extension) h₁₂.extension_right).trans (square_zero_comp _)

end Assoc

section Interchange

variable {X' Y' Z' V W T : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace T] {A' : Set X'} {B' : Set Y'}
  {C' : Set Z'} {D : Set V} {E : Set W} {F : Set T} {i' : C(X', Z')} {j' : C(Y', Z')} {k : C(Z, T)}
  {k' : C(Z', T)} {p : C(X, V)} {p' : C(X', V)} {q : C(Y, W)} {q' : C(Y', W)} {r : C(V, T)}
  {s : C(W, T)}

/-- The products of four pieces in two orders differ by the sign of the exchange of the middle
pieces. -/
theorem interchange (h₁ : IsPairGluing C C' F k k') (h₂ : IsPairGluing B A C j i)
    (h₃ : IsPairGluing B' A' C' j' i') (h₄ : IsPairGluing E D F s r)
    (h₅ : IsPairGluing B B' E q q') (h₆ : IsPairGluing A A' D p p') (e₁ : ∀ x, r (p x) = k (i x))
    (e₂ : ∀ x, r (p' x) = k' (i' x)) (e₃ : ∀ y, s (q y) = k (j y))
    (e₄ : ∀ y, s (q' y) = k' (j' y)) (ra : Res (relCoboundary A)) (rb : Res (relCoboundary B'))
    {x : Orientation (relCoboundary A)} {x' : Orientation (relCoboundary A')}
    {y : Orientation (relCoboundary B)} {y' : Orientation (relCoboundary B')}
    {z : Orientation (relCoboundary C)} {z' : Orientation (relCoboundary C')}
    {v : Orientation (relCoboundary D)} {w : Orientation (relCoboundary E)}
    {t t' : Orientation (relCoboundary F)}
    (p₁ : IsProduct h₁.extension (relRestrict k' h₁.mapsTo_right) z.toLine z'.toLine t.toLine)
    (p₂ : IsProduct h₂.extension (relRestrict i h₂.mapsTo_right) y.toLine x.toLine z.toLine)
    (p₃ : IsProduct h₃.extension (relRestrict i' h₃.mapsTo_right) y'.toLine x'.toLine z'.toLine)
    (p₄ : IsProduct h₄.extension (relRestrict r h₄.mapsTo_right) w.toLine v.toLine t'.toLine)
    (p₅ : IsProduct h₅.extension (relRestrict q' h₅.mapsTo_right) y.toLine y'.toLine w.toLine)
    (p₆ : IsProduct h₆.extension (relRestrict p' h₆.mapsTo_right) x.toLine x'.toLine v.toLine) :
    t'.toLine = ((-1) ^ ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) : ℤ) •
      t.toLine := by
  obtain ⟨ra'⟩ := x'.nonempty_res
  obtain ⟨rb'⟩ := y.nonempty_res
  have e₁₄ : h₁.extension.comp (relRestrict r h₄.mapsTo_right) =
      (relRestrict i h₂.mapsTo_right).comp h₆.extension :=
    h₁.extension_comp h₆ h₂.mapsTo_right h₄.mapsTo_right e₁ e₂
  have e₄₁ : h₄.extension.comp (relRestrict k' h₁.mapsTo_right) =
      (relRestrict q' h₅.mapsTo_right).comp h₃.extension :=
    h₄.extension_comp h₃ h₅.mapsTo_right h₁.mapsTo_right (fun y => (e₄ y).symm) fun x => (e₂ x).symm
  refine IsProduct.interchange h₁.isShortExact h₂.isShortExact h₃.isShortExact h₄.isShortExact
    h₅.isShortExact h₆.isShortExact (h₄.square_ext ?_ ?_) e₁₄ e₄₁
      (relRestrict_congr (f := k'.comp i') (g := r.comp p') (fun x => (e₂ x).symm)
        (h₁.mapsTo_right.comp h₃.mapsTo_right) (h₄.mapsTo_right.comp h₆.mapsTo_right))
      ra ra' rb' rb p₁ p₂ p₃ p₄ p₅ p₆
  · have e₅ : relRestrict (s.comp q) (mapsTo_empty (s.comp q) F) =
        relRestrict (k.comp j) (mapsTo_empty (k.comp j) F) := relRestrict_congr e₃ _ _
    have e₆ : relRestrict (s.comp q') (mapsTo_empty (s.comp q') F) =
        relRestrict (k'.comp j') (mapsTo_empty (k'.comp j') F) := relRestrict_congr e₄ _ _
    refine h₅.square_ext_of_empty ?_ ?_
    · change h₂.extension.comp (h₁.extension.comp
        (relRestrict (s.comp q) (mapsTo_empty (s.comp q) F))) = h₅.extension.comp
          ((h₄.extension.comp (relRestrict s (mapsTo_empty s F))).comp
            (relRestrict q (mapsTo_empty q ∅)))
      rw [e₅, h₄.extension_left]
      refine Eq.trans ?_ h₅.extension_left.symm
      refine Eq.trans ?_ h₂.extension_left
      exact congrArg (fun σ => h₂.extension.comp (σ.comp (relRestrict j (mapsTo_empty j ∅))))
        h₁.extension_left
    · change h₂.extension.comp (h₁.extension.comp
        (relRestrict (s.comp q') (mapsTo_empty (s.comp q') F))) = h₅.extension.comp
          ((h₄.extension.comp (relRestrict s (mapsTo_empty s F))).comp
            (relRestrict q' (mapsTo_empty q' ∅)))
      rw [e₆, h₄.extension_left]
      have e₇ : h₁.extension.comp (relRestrict (k'.comp j') (mapsTo_empty (k'.comp j') F)) = 0 :=
        (congrArg (Square.comp · (relRestrict j' (mapsTo_empty j' C'))) h₁.extension_right).trans
          (square_zero_comp _)
      rw [e₇]
      exact ((congrArg (Square.comp · (relRestrict (.id Y') (mapsTo_empty _ B')))
        h₅.extension_right).trans (square_zero_comp _)).symm
  · change h₂.extension.comp (h₁.extension.comp (relRestrict r h₄.mapsTo_right)) =
      h₅.extension.comp (h₄.extension.comp (relRestrict r h₄.mapsTo_right))
    rw [e₁₄, h₄.extension_right]
    exact (congrArg (Square.comp · h₆.extension) h₂.extension_right).trans (square_zero_comp _)

end Interchange

end IsPairGluing

end StatementNotions.OpenModuli
