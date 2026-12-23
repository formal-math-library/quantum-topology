import Canon.Supergeometry.ModuleSheaf

/-!
# Presheaves of complete modules in which sections extend by zero

A presheaf of complete topological modules over the functions on a supermanifold is a sheaf if, near
every point of an open set, a multiple of each section on this set extends by zero, and if every
neighbourhood of zero contains the multiples by the functions that vanish on finitely many members
of a cover.

## Main results

* `Supermanifold.Extendable.isInducing_restrict`: the sections on a union carry the topology induced
  from those on the pieces.
* `Supermanifold.Extendable.existsUnique_glue`: compatible sections glue.
-/

open TopologicalSpace Filter Set
open scoped Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}} {T : Opens S.space → Type u} [∀ U, AddCommGroup (T U)]
  [∀ U, Module (S.functions U) (T U)] [∀ U, Module ℝ (T U)] [∀ U, UniformSpace (T U)]
  [∀ U, IsUniformAddGroup (T U)]

/-- A presheaf of topological modules over the functions on `S` in which a multiple of each section
extends by zero near every point, and in which smallness is a condition on finitely many members of
each cover. -/
structure Extendable (res : ∀ {U V : Opens S.space}, U ≤ V → T V →ₗ[ℝ] T U) : Prop where
  restrict_restrict : ∀ {U V W : Opens S.space} (h : U ≤ V) (h' : V ≤ W) t,
    res h (res h' t) = res (h.trans h') t
  restrict_smul : ∀ {U V : Opens S.space} (h : U ≤ V) (a : S.functions V) t,
    res h (a • t) = S.restrict h a • res h t
  continuous_restrict : ∀ {U V : Opens S.space} (h : U ≤ V), Continuous (res h)
  continuous_smul : ∀ U (a : S.functions U), Continuous fun t : T U => a • t
  exists_extension : ∀ (W : Opens S.space), ∀ x ∈ W, ∃ (a : S.functions ⊤) (V : Opens S.space),
    x ∈ V ∧ S.restrict (le_top : V ≤ ⊤) a = 1 ∧ ∃ e : ∀ U, T (W ⊓ U) →L[ℝ] T U,
      (∀ {U U' : Opens S.space} (h : U' ≤ U) t,
        res h (e U t) = e U' (res (inf_le_inf_left W h) t)) ∧
      ∀ U t, e U (res (inf_le_right : W ⊓ U ≤ U) t) = S.restrict (le_top : U ≤ ⊤) a • t
  exists_finset : ∀ {ι : Type u} (V : ι → Opens S.space) (U : Opens S.space), U ≤ iSup V →
    ∀ G ∈ 𝓝 (0 : T U), ∃ M : Finset ι, ∀ g : S.functions U,
      (∀ i ∈ M, S.restrict (inf_le_right : V i ⊓ U ≤ U) g = 0) → ∀ t : T U, g • t ∈ G

namespace Extendable

variable {res : ∀ {U V : Opens S.space}, U ≤ V → T V →ₗ[ℝ] T U} (hT : Extendable res)
include hT

/-- Every compatible family of sections comes from one section up to multiples by functions that
vanish on more and more members of a cover. -/
theorem exists_approx {ι : Type u} (U : ι → Opens S.space) :
    ∃ V : ↥(iSup U) → Opens S.space, iSup U ≤ iSup V ∧
      ∀ F : Finset ↥(iSup U), ∃ (g : S.functions (iSup U))
        (φ : (∀ i, T (U i)) → T (iSup U)), Continuous φ ∧
        (∀ y ∈ F, S.restrict (inf_le_right : V y ⊓ iSup U ≤ iSup U) g = 0) ∧
        (∀ t : ∀ i, T (U i), (∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (t i) =
          res (inf_le_right : U i ⊓ U j ≤ U j) (t j)) → ∀ j, res (le_iSup U j) (φ t) =
            t j - S.restrict (le_iSup U j) g • t j) ∧
        ∀ t, φ (fun i => res (le_iSup U i) t) = t - g • t := by
  classical
  choose i hi using fun x : ↥(iSup U) => Opens.mem_iSup.1 x.2
  choose a V hV ha e he he' using fun x => hT.exists_extension (U (i x)) x.1 (hi x)
  refine ⟨V, fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hV _⟩, fun F => ?_⟩
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ => 0, continuous_const, by simp, fun t _ j => ?_, fun t => by simp⟩
    rw [map_zero, map_one (S.restrict _).toAlgHom, one_smul, sub_self]
  | insert x F _ ih =>
    obtain ⟨g, φ, hφ, hg, h, h'⟩ := ih
    refine ⟨g * (1 - S.restrict le_top (a x)), fun t => φ t + g • e x (iSup U)
      (res (inf_le_left : U (i x) ⊓ iSup U ≤ U (i x)) (t (i x))), ?_, ?_, ?_, ?_⟩
    · exact hφ.add ((hT.continuous_smul _ g).comp ((e x _).continuous.comp
        ((hT.continuous_restrict _).comp (continuous_apply _))))
    · intro y hy
      rw [map_mul (S.restrict _).toAlgHom]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [map_sub (S.restrict _).toAlgHom, map_one (S.restrict _).toAlgHom, S.restrict_restrict,
          ← S.restrict_restrict (inf_le_left : V y ⊓ iSup U ≤ V y) le_top, ha,
          map_one (S.restrict _).toAlgHom, sub_self, mul_zero]
      · rw [hg y hy, zero_mul]
    · intro t ht j
      have e' : res (inf_le_inf_left (U (i x)) (le_iSup U j))
          (res (inf_le_left : U (i x) ⊓ iSup U ≤ U (i x)) (t (i x))) =
            res (inf_le_right : U (i x) ⊓ U j ≤ U j) (t j) := by
        rw [hT.restrict_restrict, ht]
      rw [map_add, h t ht j, hT.restrict_smul, he, e', he', map_mul (S.restrict _).toAlgHom,
        map_sub (S.restrict _).toAlgHom, map_one (S.restrict _).toAlgHom, S.restrict_restrict,
        mul_smul, sub_smul, one_smul, smul_sub]
      abel
    · intro t
      have e' : res (inf_le_left : U (i x) ⊓ iSup U ≤ U (i x)) (res (le_iSup U (i x)) t) =
          res (inf_le_right : U (i x) ⊓ iSup U ≤ iSup U) t := by rw [hT.restrict_restrict]
      beta_reduce
      rw [h', e', he', mul_smul, sub_smul, one_smul, smul_sub]
      abel

/-- The sections on a union carry the topology induced from those on the pieces. -/
theorem isInducing_restrict {ι : Type u} (U : ι → Opens S.space) :
    Topology.IsInducing fun (t : T (iSup U)) i => res (le_iSup U i) t := by
  obtain ⟨V, hV, h⟩ := hT.exists_approx U
  let f : T (iSup U) →+ ∀ i, T (U i) := AddMonoidHom.pi fun i => (res (le_iSup U i)).toAddMonoidHom
  have hf : Continuous f := continuous_pi fun i => hT.continuous_restrict _
  refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero (f := f)).2
    (le_antisymm ?_ fun G hG => ?_)
  · simpa only [map_zero] using (hf.tendsto 0).le_comap
  · obtain ⟨G', hG', hG''⟩ := exists_nhds_zero_half hG
    obtain ⟨M, hM⟩ := hT.exists_finset V _ hV G' hG'
    obtain ⟨g, φ, hφ, hg, -, h'⟩ := h M
    have h₀ : φ 0 = 0 := by
      have := h' 0
      simp only [map_zero, smul_zero, sub_zero] at this
      exact this
    refine ⟨φ ⁻¹' G', hφ.continuousAt.preimage_mem_nhds (by rwa [h₀]), fun t ht => ?_⟩
    have := hG'' _ ht _ (hM g hg t)
    rwa [show φ (f t) = t - g • t from h' t, sub_add_cancel] at this

/-- Compatible sections on the members of a cover are the restrictions of exactly one section. -/
theorem existsUnique_glue [∀ U, CompleteSpace (T U)] [∀ U, T2Space (T U)] {ι : Type u}
    (U : ι → Opens S.space) (t : ∀ i, T (U i))
    (ht : ∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (t i) =
      res (inf_le_right : U i ⊓ U j ≤ U j) (t j)) :
    ∃! s : T (iSup U), ∀ i, res (le_iSup U i) s = t i := by
  obtain ⟨V, hV, h⟩ := hT.exists_approx U
  let f : T (iSup U) →+ ∀ i, T (U i) := AddMonoidHom.pi fun i => (res (le_iSup U i)).toAddMonoidHom
  have hf : Topology.IsInducing f := hT.isInducing_restrict U
  suffices t ∈ range f from by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, congrFun hs, fun s' hs' => hf.injective ((funext hs').trans hs.symm)⟩
  have hc : IsClosed (range f) := by
    exact (AddMonoidHom.isUniformInducing_of_isInducing hf).isComplete_range.isClosed
  choose g φ hφ hg h h' using h
  refine hc.mem_of_tendsto (f := fun F => f (φ F t)) (b := atTop) (tendsto_pi_nhds.2 fun j => ?_)
    (Eventually.of_forall fun F => mem_range_self _)
  have hj : Tendsto (fun F => S.restrict (le_iSup U j) (g F) • t j) atTop (𝓝 0) := fun G hG => by
    obtain ⟨M, hM⟩ := hT.exists_finset V (U j) ((le_iSup U j).trans hV) G hG
    refine mem_map.2 (mem_of_superset (mem_atTop M) fun F hF => hM _ (fun y hy => ?_) _)
    rw [S.restrict_restrict, ← S.restrict_restrict (inf_le_inf_left (V y) (le_iSup U j))
      inf_le_right, hg F y (hF hy), map_zero (S.restrict _).toAlgHom]
  refine Tendsto.congr (fun F => (h F t ht j).symm) ?_
  simpa only [sub_zero] using tendsto_const_nhds.sub hj

end Extendable

end Supermanifold

end
