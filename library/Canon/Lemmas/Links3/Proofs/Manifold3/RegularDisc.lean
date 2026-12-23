/-
Discs of regular fibres of a Seifert fibration as trivializations.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Section
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Discs of regular fibres

A disc of regular fibres of a Seifert fibration consists of a chart `j` of the space of fibres and a
solid torus `φ` over it, in which the fibres are the circles.  It is a trivialization, in the sense
of Mathlib, of the projection to the space of fibres over the image of `j`.

## Main result

* `Published3.Links.RegularDisc.isRegularDisc_iff`
-/

open Set Topology Manifold3

namespace Published3.Links.RegularDisc

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {φ : ℂ × Circle → M}
  {j : ℂ → Quotient S.fibres}

/-- A disc of regular fibres gives a trivialization over its base. -/
theorem exists_trivialization (h : S.IsRegularDisc φ j) :
    ∃ e : Bundle.Trivialization Circle S.fibreMk, e.baseSet = range j ∧
      ∀ a, φ a ∈ e.source ∧ e (φ a) = (j a.1, a.2) := by
  let eφ := h.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ
  let e := eφ.symm.trans ((h.isOpenEmbedding.toOpenPartialHomeomorph j).prod (.refl Circle))
  have he (a : ℂ × Circle) : e (φ a) = (j a.1, a.2) := by
    change (j (eφ.symm (φ a)).1, (eφ.symm (φ a)).2) = _
    rw [show eφ.symm (φ a) = a from h.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hsource : e.source = range φ := by simp [e, eφ]
  refine ⟨{
    toOpenPartialHomeomorph := e
    baseSet := range j
    open_baseSet := h.isOpenEmbedding.isOpen_range
    source_eq := ?_
    target_eq := by simp [e, eφ]
    proj_toFun := ?_ }, rfl, fun a => ⟨hsource.ge ⟨a, rfl⟩, he a⟩⟩
  · rw [hsource]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, (h.fibreMk_eq a).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨θ, hθ⟩ := (h.isTube.rel_iff (z, 1) x).1
        (S.fibreMk_eq_iff.1 ((h.fibreMk_eq (z, 1)).trans hz))
      exact ⟨_, hθ.symm⟩
  · rw [hsource]
    rintro _ ⟨a, rfl⟩
    rw [he, h.fibreMk_eq]

/-- **Discs of regular fibres** are the trivializations of the projection to the space of fibres
over the image of a chart. -/
theorem isRegularDisc_iff : S.IsRegularDisc φ j ↔ IsOpenEmbedding j ∧
    ∃ e : Bundle.Trivialization Circle S.fibreMk, e.baseSet = range j ∧
      ∀ a, φ a ∈ e.source ∧ e (φ a) = (j a.1, a.2) := by
  refine ⟨fun h => ⟨h.isOpenEmbedding, exists_trivialization h⟩, ?_⟩
  rintro ⟨hj, e, he, hφ⟩
  have hbase (a : ℂ × Circle) : S.fibreMk (φ a) = j a.1 :=
    (e.proj_toFun _ (hφ a).1).symm.trans (congrArg Prod.fst (hφ a).2)
  let f := ((hj.toOpenPartialHomeomorph j).prod (.refl Circle)).trans
    e.toOpenPartialHomeomorph.symm
  have hf : f = φ := funext fun a => by
    change e.toOpenPartialHomeomorph.symm (j a.1, a.2) = φ a
    rw [← (hφ a).2]
    exact e.left_inv (hφ a).1
  have hsource : f.source = univ := by
    simp [f, e.target_eq, he, eq_univ_iff_forall]
  refine ⟨⟨hf ▸ f.isOpenEmbedding hsource, isCoprime_one_right, one_ne_zero, fun a x => ?_⟩, hj,
    hbase⟩
  rw [← S.fibreMk_eq_iff, hbase]
  constructor
  · intro hx
    have hx' : x ∈ e.source := by
      rw [e.source_eq, he]
      exact ⟨a.1, hx⟩
    refine ⟨(e x).2 * a.2⁻¹, e.injOn hx' (hφ _).1 (Eq.trans ?_ (hφ _).2.symm)⟩
    refine Prod.ext ((e.proj_toFun x hx').trans (hx.symm.trans ?_)) ?_ <;> simp [tubeAct]
  · rintro ⟨θ, rfl⟩
    rw [hbase]
    simp [tubeAct]

end Published3.Links.RegularDisc
