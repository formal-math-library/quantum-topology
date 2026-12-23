/-
The darts of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Triangulation
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.Cobordism

/-!
# The darts of a triangulated cobordism

A triangulated cobordism without discs is closed by the cone over its boundary.  The ordered
triangles of this closed complex are the darts of the cell decomposition of the cobordism.

## Main results

* `TuraevViro.RelativeComplex.exists_hasDarts`
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} [IsEmpty ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- **The darts of a triangulated cobordism** are the ordered triangles of the complex that is
closed by the cone over the boundary with the apex `p`.  The dart of a surface is the triangle
outside that begins with its end and its start. -/
theorem exists_hasDarts (W : RelativeComplex S S' L Q) {U : Type} {O : U → U → U → U → Prop}
    (h : IsPositiveOrder O) {p : U} {e : Fin m → U} (he : Function.Injective e)
    (hne : ∀ i, e i ≠ p) (hr : ∀ {a b c d}, O a b c d → a ≠ p → a ∈ Set.range e)
    (hO : ∀ x : Fin 4 → Fin m, x ∈ Q ↔ O (e (x 1)) (e (x 2)) (e (x 3)) (e (x 0))) :
    ∃ (κ : (Σ p, W.toCobordism.manifold.Dart p) → OrderedTriangle O p)
      (out : K.Dart ⊕ K'.Dart → OrderedTriangle O p),
      W.toCobordism.HasDarts (h.darts p) κ out ∧
        ∀ d, (out d).1.1 = e (W.dartEnds d).2 ∧ (out d).1.2.1 = e (W.dartEnds d).1 := by
  let κ (x : L.Side) : OrderedTriangle O p :=
    ⟨(e (sideVertices Q x 1), e (sideVertices Q x 2), e (sideVertices Q x 3)), hne _, hne _, hne _,
      _, (hO _).1 (sideVertices_mem W.isOrientation x)⟩
  have hκ (x : L.Side) := (hO _).1 (sideVertices_mem W.isOrientation x)
  -- the triangles of the tetrahedra
  have hex {a b c d : U} (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p) (hd : d ≠ p) (ho : O a b c d) :
      ∃ x, (κ x).1 = (a, b, c) := by
    obtain ⟨a, rfl⟩ := hr ho ha
    obtain ⟨b, rfl⟩ := hr (h.flip ho) hb
    obtain ⟨c, rfl⟩ := hr (h.step (h.step ho)) hc
    obtain ⟨d, rfl⟩ := hr (h.step (h.step (h.flip ho))) hd
    obtain ⟨x, hx, -⟩ := existsUnique_sideVertices W.isOrientation ((hO ![d, a, b, c]).2 ho)
    exact ⟨x, by simp only [κ, hx]; rfl⟩
  have hout (x : L.Side) : κ x ∉ (h.darts p).outer := fun hx => hne _ (h.eq (hκ x) hx)
  have hinj : Function.Injective κ := fun x y hxy => by
    refine side_eq_of_forall_ne W.isOrientation fun i hi => ?_
    fin_cases i
    exacts [absurd rfl hi, he (congrArg (·.1.1) hxy), he (congrArg (·.1.2.1) hxy),
      he (congrArg (·.1.2.2) hxy)]
  have hglue {x y : L.Side} (hxy : AreGlued Q x y) : κ y = (h.darts p).glue (κ x) := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    exacts [congrArg e (hxy 1 (by decide)), congrArg e (hxy 2 (by decide)),
      congrArg e (hxy 3 (by decide))]
  have hglue' {x y : L.Side} (hxy : κ y = (h.darts p).glue (κ x)) : AreGlued Q x y := by
    intro i hi
    fin_cases i
    exacts [absurd rfl hi, he (congrArg (·.1.1) hxy), he (congrArg (·.1.2.1) hxy),
      he (congrArg (·.1.2.2) hxy)]
  have hrange (t : OrderedTriangle O p) (ht : t ∉ (h.darts p).outer) : ∃ x, κ x = t := by
    obtain ⟨d, hd⟩ := t.2.2.2.2
    obtain ⟨x, hx⟩ := hex t.2.1 t.2.2.1 t.2.2.2.1 (fun e => ht (e ▸ hd)) hd
    exact ⟨x, Subtype.ext hx⟩
  have hfree (x : L.Side) : (h.darts p).glue (κ x) ∈ (h.darts p).outer ↔
      ¬ ∃ y, AreGlued Q x y := by
    refine ⟨fun hx ⟨y, hy⟩ => hout y (hglue hy ▸ hx), fun hx => by_contra fun ht => hx ?_⟩
    obtain ⟨y, hy⟩ := hrange _ ht
    exact ⟨y, hglue' hy⟩
  have hmemOut (d : K.Dart ⊕ K'.Dart) : (h.darts p).glue (κ (W.dartSide d)) ∈ (h.darts p).outer :=
    (hfree _).2 (W.isSideOf_dartSide d).not_areGlued
  have hends (d : K.Dart ⊕ K'.Dart) : ((h.darts p).glue (κ (W.dartSide d))).1.1 =
      e (W.dartEnds d).2 ∧ ((h.darts p).glue (κ (W.dartSide d))).1.2.1 = e (W.dartEnds d).1 :=
    ⟨congrArg (fun a : Fin m × Fin m => e a.2) (W.isSideOf_dartSide d).1,
      congrArg (fun a : Fin m × Fin m => e a.1) (W.isSideOf_dartSide d).1⟩
  refine ⟨κ, fun d => (h.darts p).glue (κ (W.dartSide d)), ⟨hinj, ?_, ?_, ?_, ?_, ?_, fun _ => rfl,
    ?_⟩, hends⟩
  · exact Set.ext fun t => ⟨fun ⟨x, hx⟩ => hx ▸ hout x, hrange t⟩
  · refine Set.ext fun t => ⟨fun ⟨d, hd⟩ => hd ▸ hmemOut d, fun ht => ?_⟩
    obtain ⟨x, hx⟩ := hrange _ ((h.darts p).glue_notMem t ht)
    obtain ⟨d, hd⟩ := W.exists_dart ((hfree x).1 (by rwa [hx, (h.darts p).glue_glue]))
    exact ⟨d, by beta_reduce; rw [hd.eq_dartSide, hx, (h.darts p).glue_glue]⟩
  · intro x
    have hf : ∀ i, sideVertices Q (W.toCobordism.manifold.toCellGluing.flip x) i = _ :=
      congrFun (sideVertices_flip Q x)
    refine (h.flipTriangle_eq (congrArg e (hf 1)) (congrArg e (hf 2)) (.inl ⟨?_, hne _⟩)).symm
    exact (congrArg (fun i => O _ _ _ (e i)) (hf 3)).mpr (hκ x)
  · intro x
    have hn : ∀ i, sideVertices Q (W.toCobordism.manifold.toCellGluing.step x) i = _ :=
      congrFun (sideVertices_nextSide Q x)
    exact Subtype.ext (Prod.ext (congrArg e (hn 1)) (Prod.ext (congrArg e (hn 2))
      (congrArg e (hn 3))))
  · intro x hx
    obtain ⟨y, hy⟩ := (isInterior_iff W.isOrientation).1 hx
    exact (congrArg κ (hy.glueSide_eq W.isOrientation)).trans (hglue hy)
  · intro d
    have hs : W.dartEnds (Sum.map S.toMap.flip S'.toMap.flip d) = (W.dartEnds d).swap := by
      obtain d | d := d <;> rfl
    have h₁ := hends d
    have h₂ := hends (Sum.map S.toMap.flip S'.toMap.flip d)
    have h₃ := h.flip (hmemOut (Sum.map S.toMap.flip S'.toMap.flip d))
    rw [hs] at h₂
    rw [h₂.1.trans h₁.2.symm, h₂.2.trans h₁.1.symm] at h₃
    exact h.flipTriangle_eq (h₂.1.trans h₁.2.symm) (h₂.2.trans h₁.1.symm) (.inr ⟨hmemOut d, h₃⟩)

end TuraevViro.RelativeComplex
