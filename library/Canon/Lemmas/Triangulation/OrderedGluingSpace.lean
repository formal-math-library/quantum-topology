/-
The space of an ordered gluing of tetrahedra.
-/
import Canon.Topology.Triangulation.OrderedGluing
import Mathlib.Algebra.BigOperators.Fin
import Canon.Lemmas.Topology.ClosedMapHausdorff
import Mathlib.Analysis.Convex.Topology

/-!
# Points identified in an ordered gluing

Two points identified in the glued space have the same nonzero coordinates in order, and their
open faces are identified point by point by the order-preserving map of the vertices. As there
are finitely many such maps, the identifications form a closed relation and the glued space is
compact and Hausdorff.

## Main definitions and results

* `OrderedGluing.IsTransfer`: a vertex map identifying a closed face of one tetrahedron with one
  of another.
* `OrderedGluing.toSpace_eq_toSpace_iff`.
* `OrderedGluing.t2Space`.
-/

noncomputable section

open Set Topology

namespace stdSimplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A coordinate of the image under a map that is injective on the support. -/
theorem map_apply_of_injOn {φ : ι → κ} {s : Set ι} (hφ : InjOn φ s) {z : stdSimplex ℝ ι}
    (hz : Function.support (z : ι → ℝ) ⊆ s) {a : ι} (ha : a ∈ s) : map φ z (φ a) = z a := by
  rw [map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single_of_mem a (by simp) fun b hb hba => ?_
  by_contra h
  exact hba (hφ (hz h) ha (Finset.mem_filter.1 hb).2)

/-- The support of the image is the image of the support. -/
theorem support_map (φ : ι → κ) (z : stdSimplex ℝ ι) :
    Function.support (map φ z : κ → ℝ) = φ '' Function.support (z : ι → ℝ) := by
  ext b
  rw [Function.mem_support, map_coe, FunOnFinite.linearMap_apply_apply, Ne,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le z i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, mem_image,
    Function.mem_support]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, h, hi⟩, fun ⟨i, h, hi⟩ => ⟨i, hi, h⟩⟩

end stdSimplex

namespace OrderedGluing

variable (K : OrderedGluing)

/-- The map `φ` of the vertices identifies the face `s` of the tetrahedron `t` with a face of the
tetrahedron `t'`, in order. -/
structure IsTransfer (t t' : Fin K.numTet) (φ : Fin 4 → Fin 4) (s : Set (Fin 4)) : Prop where
  /-- It keeps the order of the vertices of the face. -/
  strictMonoOn : StrictMonoOn φ s
  /-- It identifies the points of the face. -/
  toSpace_map : ∀ z : stdSimplex ℝ (Fin 4), Function.support (z : Fin 4 → ℝ) ⊆ s →
    K.toSpace t z = K.toSpace t' (stdSimplex.map φ z)

variable {K}

/-- A gluing step can be taken back through the partner side. -/
theorem GlueStep.reverse {a b : Fin K.numTet × stdSimplex ℝ (Fin 4)} (h : K.GlueStep a b) :
    K.GlueStep b a := by
  obtain ⟨i, hi, hb, hj⟩ := h
  have hp : (b.1, (K.partner (a.1, i)).2) = K.partner (a.1, i) := by rw [hb]
  refine ⟨(K.partner (a.1, i)).2, ?_, by rw [hp, K.partner_partner], fun j => by
    rw [hp, K.partner_partner]
    exact (hj j).symm⟩
  have ha' := stdSimplex.sum_eq_one a.2
  have hb' := stdSimplex.sum_eq_one b.2
  rw [Fin.sum_univ_succAbove _ i] at ha'
  rw [Fin.sum_univ_succAbove _ (K.partner (a.1, i)).2] at hb'
  simp only [show ∀ j : Fin 3, b.2 ((K.partner (a.1, i)).2.succAbove j) = a.2 (i.succAbove j) from hj] at hb'
  show b.2 _ = 0
  linarith [show a.2 i = 0 from hi]

/-- Transfers compose. -/
theorem IsTransfer.comp {t t' t'' : Fin K.numTet} {φ ψ : Fin 4 → Fin 4} {s : Set (Fin 4)}
    (h : K.IsTransfer t t' φ s) (h' : K.IsTransfer t' t'' ψ (φ '' s)) :
    K.IsTransfer t t'' (ψ ∘ φ) s := by
  refine ⟨h'.strictMonoOn.comp h.strictMonoOn (mapsTo_image φ s), fun z hz => ?_⟩
  rw [h.toSpace_map z hz, h'.toSpace_map _ (by rw [stdSimplex.support_map]; exact image_mono hz),
    stdSimplex.map_comp_apply]

/-- The side opposite to a vertex is transferred to its partner, and gluing steps through this
side are this transfer. -/
theorem exists_isTransfer_side (t : Fin K.numTet) (i : Fin 4) :
    ∃ φ, K.IsTransfer t (K.partner (t, i)).1 φ {x | x ≠ i} ∧
      ∀ z z' : stdSimplex ℝ (Fin 4), z i = 0 →
        (∀ k : Fin 3, z' ((K.partner (t, i)).2.succAbove k) = z (i.succAbove k)) →
          z' = stdSimplex.map φ z := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 4 → Fin 4,
      ∀ k : Fin 3, φ (i.succAbove k) = (K.partner (t, i)).2.succAbove k :=
    ⟨Fin.insertNth i 0 (K.partner (t, i)).2.succAbove, fun k => Fin.insertNth_apply_succAbove ..⟩
  have hmono : StrictMonoOn φ {x | x ≠ i} := fun x hx y hy hxy => by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hy
    rw [hφ, hφ]
    exact Fin.strictMono_succAbove _ ((Fin.strictMono_succAbove i).lt_iff_lt.1 hxy)
  have hcoord : ∀ (z : stdSimplex ℝ (Fin 4)), z i = 0 → ∀ k : Fin 3,
      stdSimplex.map φ z ((K.partner (t, i)).2.succAbove k) = z (i.succAbove k) :=
    fun z hz k => by
    rw [← hφ k]
    exact stdSimplex.map_apply_of_injOn (s := {x | x ≠ i}) hmono.injOn
      (fun x hx (e : x = i) => hx (e ▸ hz)) (Fin.succAbove_ne i k)
  refine ⟨φ, ⟨hmono, fun z hz => ?_⟩, fun z z' hz hz' => Subtype.ext (funext fun c => ?_)⟩
  · have hi : z i = 0 := by
      by_contra h
      exact hz h rfl
    have hstep : K.GlueStep (t, z) ((K.partner (t, i)).1, stdSimplex.map φ z) :=
      ⟨i, hi, rfl, hcoord z hi⟩
    exact Quot.sound hstep
  · rcases eq_or_ne c (K.partner (t, i)).2 with rfl | hc
    · have ha := stdSimplex.sum_eq_one (stdSimplex.map φ z)
      have hb := stdSimplex.sum_eq_one z'
      rw [Fin.sum_univ_succAbove _ (K.partner (t, i)).2] at ha hb
      simp only [hcoord z hz] at ha
      simp only [hz'] at hb
      exact (eq_sub_of_add_eq hb).trans (eq_sub_of_add_eq ha).symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc
      exact (hz' k).trans (hcoord z hz k).symm

/-- A gluing step is a transfer of the face spanned by the point. -/
theorem exists_isTransfer_of_glueStep {a b : Fin K.numTet × stdSimplex ℝ (Fin 4)}
    (h : K.GlueStep a b) :
    ∃ φ, K.IsTransfer a.1 b.1 φ (Function.support (a.2 : Fin 4 → ℝ)) ∧
      b.2 = stdSimplex.map φ a.2 := by
  obtain ⟨i, hi, hb, hj⟩ := h
  obtain ⟨φ, hφ, hmap⟩ := exists_isTransfer_side (K := K) a.1 i
  have hs : Function.support (a.2 : Fin 4 → ℝ) ⊆ {x | x ≠ i} := fun x hx (e : x = i) => hx (e ▸ hi)
  exact ⟨φ, ⟨hφ.strictMonoOn.mono hs, fun z hz => hb ▸ hφ.toSpace_map z (hz.trans hs)⟩,
    hmap a.2 b.2 hi hj⟩

/-- Identified points are identified by a transfer of the spanned faces. -/
theorem exists_isTransfer {a b : Fin K.numTet × stdSimplex ℝ (Fin 4)}
    (h : Relation.ReflTransGen K.GlueStep a b) :
    ∃ φ, K.IsTransfer a.1 b.1 φ (Function.support (a.2 : Fin 4 → ℝ)) ∧
      b.2 = stdSimplex.map φ a.2 := by
  induction h with
  | refl =>
    exact ⟨id, ⟨strictMonoOn_id, fun z _ => by rw [stdSimplex.map_id_apply]⟩,
      (stdSimplex.map_id_apply _).symm⟩
  | tail _ hstep ih =>
    obtain ⟨φ, hφ, hb⟩ := ih
    obtain ⟨ψ, hψ, hc⟩ := exists_isTransfer_of_glueStep hstep
    rw [hb, stdSimplex.support_map] at hψ
    exact ⟨ψ ∘ φ, hφ.comp hψ, by rw [hc, hb, stdSimplex.map_comp_apply]⟩

/-- **Identified points.** Two points are equal in the glued space exactly when gluing steps lead
from one to the other. -/
theorem toSpace_eq_toSpace_iff {t t' : Fin K.numTet} {x y : stdSimplex ℝ (Fin 4)} :
    K.toSpace t x = K.toSpace t' y ↔ Relation.ReflTransGen K.GlueStep (t, x) (t', y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ {a b}, Relation.EqvGen K.GlueStep a b → Relation.ReflTransGen K.GlueStep a b ∧
        Relation.ReflTransGen K.GlueStep b a := by
      intro a b h
      induction h with
      | rel a b h => exact ⟨.single h, .single (GlueStep.reverse h)⟩
      | refl a => exact ⟨.refl, .refl⟩
      | symm a b _ ih => exact ⟨ih.2, ih.1⟩
      | trans a b c _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
    exact (key (Quot.eqvGen_exact h)).1
  · have key : ∀ b, Relation.ReflTransGen K.GlueStep (t, x) b →
        K.toSpace t x = Quot.mk K.GlueStep b := fun b h => by
      induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (Quot.sound hstep)
    exact key _ h

/-- Two points are identified exactly when a transfer of the face spanned by the first one carries
it to the second. -/
theorem toSpace_eq_toSpace_iff_exists_isTransfer {t t' : Fin K.numTet}
    {x y : stdSimplex ℝ (Fin 4)} :
    K.toSpace t x = K.toSpace t' y ↔
      ∃ φ, K.IsTransfer t t' φ (Function.support (x : Fin 4 → ℝ)) ∧ y = stdSimplex.map φ x :=
  ⟨fun h => exists_isTransfer (toSpace_eq_toSpace_iff.1 h), by
    rintro ⟨φ, hφ, rfl⟩
    exact hφ.toSpace_map x subset_rfl⟩

variable (K)

/-- The identifications form a closed relation. -/
theorem isClosed_setOf_toSpace_eq (t t' : Fin K.numTet) :
    IsClosed {p : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
      K.toSpace t p.1 = K.toSpace t' p.2} := by
  have e : {p : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
      K.toSpace t p.1 = K.toSpace t' p.2} =
      ⋃ q ∈ {q : (Fin 4 → Fin 4) × Set (Fin 4) | K.IsTransfer t t' q.1 q.2},
        ({p | ∀ a, a ∉ q.2 → p.1 a = 0} ∩ {p | p.2 = stdSimplex.map q.1 p.1}) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, Prod.exists]
    rw [toSpace_eq_toSpace_iff_exists_isTransfer]
    constructor
    · rintro ⟨φ, hφ, hy⟩
      exact ⟨φ, _, hφ, fun a ha => by simpa using ha, hy⟩
    · rintro ⟨φ, s, hφ, hs, hy⟩
      have hsupp : Function.support (x : Fin 4 → ℝ) ⊆ s := fun a ha => by
        by_contra h
        exact ha (hs a h)
      exact ⟨φ, ⟨hφ.strictMonoOn.mono hsupp, fun z hz => hφ.toSpace_map z (hz.trans hsupp)⟩, hy⟩
  rw [e]
  refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun q _ => IsClosed.inter ?_
    (isClosed_eq continuous_snd ((stdSimplex.continuous_map q.1).comp continuous_fst))
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst))
      continuous_const

/-- The map of the tetrahedra onto the glued space is closed. -/
theorem isClosedMap_toSpace : IsClosedMap (Quot.mk K.GlueStep) := by
  intro A hA
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  refine (isQuotientMap_quot_mk.isClosed_preimage).1 ?_
  have e : Quot.mk K.GlueStep ⁻¹' (Quot.mk K.GlueStep '' A) =
      ⋃ t' : Fin K.numTet, Prod.mk t' '' (⋃ t : Fin K.numTet, Prod.snd ''
        ({p : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
          K.toSpace t p.1 = K.toSpace t' p.2} ∩ {p | (t, p.1) ∈ A})) := by
    ext ⟨t', y⟩
    constructor
    · rintro ⟨⟨t, x⟩, hx, h⟩
      exact mem_iUnion.2 ⟨t', y, mem_iUnion.2 ⟨t, (x, y), ⟨h, hx⟩, rfl⟩, rfl⟩
    · intro hy
      obtain ⟨t'', w, hw, he⟩ := mem_iUnion.1 hy
      obtain ⟨t, ⟨x, _⟩, ⟨h, hx⟩, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨(t, x), hx, h⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun t' => ?_
  refine (IsCompact.image ?_ (Continuous.prodMk_right t')).isClosed
  refine isCompact_iUnion fun t => IsCompact.image ?_ continuous_snd
  exact ((K.isClosed_setOf_toSpace_eq t t').inter
    (hA.preimage ((Continuous.prodMk_right t).comp continuous_fst))).isCompact

/-- **The glued space is Hausdorff.** -/
instance t2Space : T2Space K.Space := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  refine Topology.t2Space_of_isClosedMap (f := Quot.mk K.GlueStep) K.isClosedMap_toSpace
    Quot.mk_surjective fun y => ?_
  obtain ⟨a, rfl⟩ := Quot.exists_rep y
  exact IsClosed.preimage continuous_quot_mk
    ((image_singleton (f := Quot.mk K.GlueStep) (a := a)) ▸
      K.isClosedMap_toSpace _ isClosed_singleton)

end OrderedGluing

end
