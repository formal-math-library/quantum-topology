import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Making labellings: local constancy, restriction, gluing and extension

Constancy along paths may be checked locally, so labellings on open sets that agree where they
meet glue; and a labelling of a set extends to any larger set from which paths lead into it,
uniquely up to paths inside it.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

open Path

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  {act : FundamentalGroup M x₀ → V → V} {W W' : Set M}

/-- The beginning of a path up to time `t`. -/
def initialSegment {x y : M} (η : Path x y) (t : I) : Path x (η t) :=
  (η.subpath 0 t).cast η.source.symm rfl

/-- An initial segment followed by a piece of the path is the longer initial segment. -/
theorem mk_initialSegment_trans {x y : M} (η : Path x y) (t s : I) :
    (Homotopic.Quotient.mk (initialSegment η t)).trans (.mk (η.subpath t s)) =
      Homotopic.Quotient.mk (initialSegment η s) := by
  rw [← Homotopic.Quotient.mk_trans, Homotopic.Quotient.eq]
  exact Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath η 0 t s⟩ η.source.symm rfl

/-- A function on path classes is constant along every path in `W` as soon as every point of `W`
has a neighbourhood in which this holds. -/
theorem apply_trans_eq_of_local {α : Type*} (q : ∀ x ∈ W, Homotopic.Quotient x₀ x → α)
    (hloc : ∀ z ∈ W, ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx : x ∈ W) (hy : y ∈ W)
      (p : Homotopic.Quotient x₀ x)
      (η : Path x y), (∀ t, η t ∈ O ∩ W) → q y hy (p.trans (.mk η)) = q x hx p)
    {x y : M} (hx : x ∈ W) (hy : y ∈ W) (p : Homotopic.Quotient x₀ x) (η : Path x y)
    (hη : ∀ t, η t ∈ W) : q y hy (p.trans (.mk η)) = q x hx p := by
  set φ : I → α := fun t => q (η t) (hη t) (p.trans (.mk (initialSegment η t))) with hφ
  have hlc : IsLocallyConstant φ := by
    refine (IsLocallyConstant.iff_eventually_eq φ).2 fun t => ?_
    obtain ⟨O, hO, h⟩ := hloc (η t) (hη t)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (η.continuous.continuousAt.preimage_mem_nhds hO)
    refine eventually_of_mem (Metric.ball_mem_nhds t hε) fun s hs => ?_
    have := h (η t) (η s) (hη t) (hη s) (p.trans (.mk (initialSegment η t))) (η.subpath t s)
      fun u => by
        have hu : η.subpath t s u ∈ range (η.subpath t s) := mem_range_self u
        rw [Path.range_subpath] at hu
        obtain ⟨w, hw, hwu⟩ := hu
        refine ⟨hwu ▸ hsub ?_, hwu ▸ hη w⟩
        rw [Metric.mem_ball, Subtype.dist_eq]
        calc dist (w : ℝ) t ≤ dist (s : ℝ) t := by
              rw [Real.dist_eq, Real.dist_eq]
              exact abs_sub_left_of_mem_uIcc (show (w : ℝ) ∈ uIcc (t : ℝ) s from hw)
          _ < ε := hs
    rw [Homotopic.Quotient.trans_assoc, mk_initialSegment_trans] at this
    exact this
  have h01 := hlc.apply_eq_of_preconnectedSpace 0 1
  have e0 : φ 0 = q x hx p := by
    have : ∀ (x' : M) (hx' : x' ∈ W) (_ : x' = x) (P : Path x x'), (∀ t, P t = x) →
        q x' hx' (p.trans (.mk P)) = q x hx p := by
      rintro x' hx' rfl P hP
      have : P = Path.refl x' := Path.ext (funext hP)
      rw [this, Homotopic.Quotient.mk_refl, Homotopic.Quotient.trans_refl]
    exact this _ _ η.source _ fun t => by simp [initialSegment]
  have e1 : φ 1 = q y hy (p.trans (.mk η)) := by
    have : ∀ (y' : M) (hy' : y' ∈ W) (_ : y' = y) (P : Path x y'), (∀ t, P t = η t) →
        q y' hy' (p.trans (.mk P)) = q y hy (p.trans (.mk η)) := by
      rintro y' hy' rfl P hP
      rw [show P = η from Path.ext (funext hP)]
    exact this _ _ η.target _ fun t => by simp [initialSegment]
  rw [← e1, ← h01, e0]

namespace Labelling

/-- A labelling restricts to smaller sets. -/
def restrict (L : Labelling act W) (h : W' ⊆ W) : Labelling act W' where
  toFun x hx p := L.toFun x (h hx) p
  map_loop x hx g p := L.map_loop x (h hx) g p
  map_path x y hx hy p η hη := L.map_path x y (h hx) (h hy) p η fun t => h (hη t)

/-- A labelling followed by a map that commutes with the actions. -/
def mapLabel {V' : Type*} {act' : FundamentalGroup M x₀ → V' → V'} (L : Labelling act W)
    (f : V → V') (hf : ∀ g v, f (act g v) = act' g (f v)) : Labelling act' W where
  toFun x hx p := f (L.toFun x hx p)
  map_loop x hx g p := by rw [L.map_loop, hf]
  map_path x y hx hy p η hη := by rw [L.map_path x y hx hy p η hη]

/-- A labelling from a function that is constant along short paths. -/
def ofLocal (q : ∀ x ∈ W, Homotopic.Quotient x₀ x → V)
    (hloop : ∀ (x : M) (hx : x ∈ W) (g : FundamentalGroup M x₀) (p : Homotopic.Quotient x₀ x),
      q x hx (g.toPath.trans p) = act g⁻¹ (q x hx p))
    (hloc : ∀ z ∈ W, ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx : x ∈ W) (hy : y ∈ W)
      (p : Homotopic.Quotient x₀ x)
      (η : Path x y), (∀ t, η t ∈ O ∩ W) → q y hy (p.trans (.mk η)) = q x hx p) :
    Labelling act W where
  toFun := q
  map_loop := hloop
  map_path _ _ hx hy p η hη := apply_trans_eq_of_local q hloc hx hy p η hη

open Classical in
/-- Labellings of two open sets that agree where they meet glue. -/
def union {W₁ W₂ : Set M} (L₁ : Labelling act W₁) (L₂ : Labelling act W₂) (h₁ : IsOpen W₁)
    (h₂ : IsOpen W₂)
    (h : ∀ (x : M) (hx₁ : x ∈ W₁) (hx₂ : x ∈ W₂) (p : Homotopic.Quotient x₀ x),
      L₁.toFun x hx₁ p = L₂.toFun x hx₂ p) : Labelling act (W₁ ∪ W₂) :=
  ofLocal
    (fun x hx p => if hx₁ : x ∈ W₁ then L₁.toFun x hx₁ p
      else L₂.toFun x (hx.resolve_left hx₁) p)
    (fun x hx g p => by
      split_ifs with hx₁
      · exact L₁.map_loop x hx₁ g p
      · exact L₂.map_loop x _ g p)
    (fun z hz => by
      rcases hz with hz | hz
      · refine ⟨W₁, h₁.mem_nhds hz, fun x y hx hy p η hη => ?_⟩
        rw [dif_pos (η.target ▸ (hη 1).1), dif_pos (η.source ▸ (hη 0).1)]
        exact L₁.map_path x y _ _ p η fun t => (hη t).1
      · refine ⟨W₂, h₂.mem_nhds hz, fun x y hx hy p η hη => ?_⟩
        have hx₂ : x ∈ W₂ := η.source ▸ (hη 0).1
        have hy₂ : y ∈ W₂ := η.target ▸ (hη 1).1
        have e := L₂.map_path x y hx₂ hy₂ p η fun t => (hη t).1
        split_ifs with hy₁ hx₁ hx₁
        · rw [h y hy₁ hy₂, h x hx₁ hx₂, e]
        · rw [h y hy₁ hy₂, e]
        · rw [h x hx₁ hx₂, e]
        · exact e)

/-- A labelling of `W` extends to a set `W'` in which every point has a path into `W`, when every
path of `W'` with both ends in `W` is homotopic in `M` to one inside `W`. -/
def extend (L : Labelling act W) (h₁ : ∀ x ∈ W', ∃ c ∈ W, ∃ η : Path x c, ∀ t, η t ∈ W')
    (h₂ : ∀ (a b : M), a ∈ W → b ∈ W → ∀ ζ : Path a b, (∀ t, ζ t ∈ W') →
      ∃ ζ' : Path a b, (∀ t, ζ' t ∈ W) ∧ ζ.Homotopic ζ') : Labelling act W' where
  toFun x hx p :=
    L.toFun (h₁ x hx).choose (h₁ x hx).choose_spec.1
      (p.trans (.mk (h₁ x hx).choose_spec.2.choose))
  map_loop x hx g p := by
    rw [Homotopic.Quotient.trans_assoc]
    exact L.map_loop _ _ g _
  map_path x y hx hy p η hη := by
    set a := (h₁ x hx).choose
    set b := (h₁ y hy).choose
    have ha : a ∈ W := (h₁ x hx).choose_spec.1
    have hb : b ∈ W := (h₁ y hy).choose_spec.1
    set α := (h₁ x hx).choose_spec.2.choose
    set β := (h₁ y hy).choose_spec.2.choose
    have hζ : ∀ t, (α.symm.trans (η.trans β)) t ∈ W' := by
      intro t
      have ht : (α.symm.trans (η.trans β)) t ∈ range (α.symm.trans (η.trans β)) :=
        mem_range_self t
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
      · exact (h₁ x hx).choose_spec.2.choose_spec s
      · exact hη s
      · exact (h₁ y hy).choose_spec.2.choose_spec s
    obtain ⟨ζ', hζ', hom⟩ := h₂ a b ha hb _ hζ
    rw [← L.map_path a b ha hb (p.trans (.mk α)) ζ' hζ', ← Homotopic.Quotient.eq.2 hom]
    congr 1
    simp only [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
      Homotopic.Quotient.trans_assoc]
    rw [← Homotopic.Quotient.trans_assoc (Homotopic.Quotient.mk α)
      (Homotopic.Quotient.symm (Homotopic.Quotient.mk α)),
      Homotopic.Quotient.trans_symm, Homotopic.Quotient.refl_trans]

/-- The extended label may be computed along any path into the smaller set. -/
theorem extend_apply (L : Labelling act W)
    (h₁ : ∀ x ∈ W', ∃ c ∈ W, ∃ η : Path x c, ∀ t, η t ∈ W')
    (h₂ : ∀ (a b : M), a ∈ W → b ∈ W → ∀ ζ : Path a b, (∀ t, ζ t ∈ W') →
      ∃ ζ' : Path a b, (∀ t, ζ' t ∈ W) ∧ ζ.Homotopic ζ')
    {x c : M} (hx : x ∈ W') (hc : c ∈ W) (p : Homotopic.Quotient x₀ x) (η : Path x c)
    (hη : ∀ t, η t ∈ W') :
    (L.extend h₁ h₂).toFun x hx p = L.toFun c hc (p.trans (.mk η)) := by
  set α := (h₁ x hx).choose_spec.2.choose
  have ha : (h₁ x hx).choose ∈ W := (h₁ x hx).choose_spec.1
  have hζ : ∀ t, (α.symm.trans η) t ∈ W' := by
    intro t
    have ht : (α.symm.trans η) t ∈ range (α.symm.trans η) := mem_range_self t
    rw [Path.trans_range, Path.symm_range] at ht
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact (h₁ x hx).choose_spec.2.choose_spec s
    · exact hη s
  obtain ⟨ζ', hζ', hom⟩ := h₂ _ c ha hc _ hζ
  show L.toFun _ ha (p.trans (.mk α)) = _
  rw [← L.map_path _ c ha hc (p.trans (.mk α)) ζ' hζ', ← Homotopic.Quotient.eq.2 hom]
  congr 1
  simp only [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
      Homotopic.Quotient.trans_assoc]
  rw [← Homotopic.Quotient.trans_assoc (Homotopic.Quotient.mk α)
      (Homotopic.Quotient.symm (Homotopic.Quotient.mk α)),
    Homotopic.Quotient.trans_symm, Homotopic.Quotient.refl_trans]

end Labelling

end Canon
