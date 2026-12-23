/-
Small boxes across the core of an annulus with sides.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Path

/-!
# Boxes across the core

Near a point of the core of an annulus with open middle and two sides, a box of the annulus is a
neighbourhood in which paths with the same ends are homotopic and from every point of which the
point of the core is reached inside either side.

## Main results

* `StableMappingClass.exists_box_across_core`: the box.
-/

open Set Topology Function

noncomputable section

namespace StableMappingClass

/-- An open embedded convex set of the plane, cut by two sets along the axis, is a neighbourhood
as in van Kampen's theorem for closed sets. -/
theorem exists_box_of_convex {X : Type*} [TopologicalSpace X] {U : Set (ℝ × ℝ)}
    (hUc : Convex ℝ U) {φ : C(↥U, X)} (hφ : IsOpenEmbedding φ) (h0 : (0 : ℝ × ℝ) ∈ U)
    {A₁ A₂ : Set X} (h₁ : ∀ u, φ u ∈ A₁ ↔ 0 ≤ (u : ℝ × ℝ).2)
    (h₂ : ∀ u, φ u ∈ A₂ ↔ (u : ℝ × ℝ).2 ≤ 0) :
    ∃ V W : Set X, IsOpen V ∧ φ ⟨0, h0⟩ ∈ V ∧ V ⊆ W ∧
      (∀ (u v : X) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ A₁, JoinedIn (W ∩ A₁) y (φ ⟨0, h0⟩)) ∧
      ∀ y ∈ V ∩ A₂, JoinedIn (W ∩ A₂) y (φ ⟨0, h0⟩) := by
  refine ⟨range φ, range φ, hφ.isOpen_range, mem_range_self _, Subset.rfl, ?_, ?_, ?_⟩
  · intro u v p q hp hq
    let L := hφ.isEmbedding.toHomeomorph
    obtain ⟨a, rfl⟩ : u ∈ range φ := p.source ▸ hp 0
    obtain ⟨b, rfl⟩ : v ∈ range φ := p.target ▸ hp 1
    have lift : ∀ r : Path (φ a) (φ b), (∀ t, r t ∈ range φ) →
        ∃ r' : Path a b, r'.map φ.continuous = r := fun r hr => by
      refine ⟨⟨⟨fun t => L.symm ⟨r t, hr t⟩, by fun_prop⟩, ?_, ?_⟩, Path.ext (funext fun t => ?_)⟩
      · exact L.injective (by rw [L.apply_symm_apply]; exact Subtype.ext r.source)
      · exact L.injective (by rw [L.apply_symm_apply]; exact Subtype.ext r.target)
      · exact congrArg Subtype.val (L.apply_symm_apply ⟨r t, hr t⟩)
    obtain ⟨p', rfl⟩ := lift p hp
    obtain ⟨q', rfl⟩ := lift q hq
    have : SimplyConnectedSpace ↥U := by
      have : ContractibleSpace ↥U := hUc.contractibleSpace ⟨0, h0⟩
      infer_instance
    exact (SimplyConnectedSpace.paths_homotopic p' q').map φ
  all_goals
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    refine JoinedIn.ofLine (f := fun t : ℝ => φ (if h : t ∈ Icc (0 : ℝ) 1 then
        ⟨(1 - t) • (u : ℝ × ℝ) + t • (0 : ℝ × ℝ),
          hUc u.2 h0 (by linarith [h.2]) h.1 (by ring)⟩ else ⟨0, h0⟩)) ?_ ?_ ?_ ?_
    · refine φ.continuous.comp_continuousOn ?_
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun t : Icc (0 : ℝ) 1 =>
          (⟨(1 - (t : ℝ)) • (u : ℝ × ℝ) + (t : ℝ) • (0 : ℝ × ℝ),
            hUc u.2 h0 (by linarith [t.2.2]) t.2.1 (by ring)⟩ : ↥U) := by fun_prop
      exact this.congr fun t => by rw [Set.domRestrict_apply, dif_pos t.2]
    · simp
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      simp only [dif_pos ht]
      first
        | (rw [h₁] at hu ⊢; show 0 ≤ _; simp; exact mul_nonneg (by linarith [ht.2]) hu)
        | (rw [h₂] at hu ⊢; show _ ≤ (0 : ℝ); simp
           exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hu)

/-- **The box.**  Around every point of the core of an annulus whose open middle is open and which
is cut at its core by `A₁` above and `A₂` below, there is a neighbourhood as in van Kampen's
theorem for closed sets. -/
theorem exists_box_across_core {X : Type*} [TopologicalSpace X]
    {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) {A₁ A₂ : Set X}
    (hside : ∀ p, ((e p ∈ A₂ ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e p ∈ A₁ ↔ 1 / 2 ≤ (p.2 : ℝ))))
    {p₀ : Circle × Icc (0 : ℝ) 1} (hp₀ : (p₀.2 : ℝ) = 1 / 2) :
    ∃ V W : Set X, IsOpen V ∧ e p₀ ∈ V ∧ V ⊆ W ∧
      (∀ (u v : X) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ A₁, JoinedIn (W ∩ A₁) y (e p₀)) ∧
      ∀ y ∈ V ∩ A₂, JoinedIn (W ∩ A₂) y (e p₀) := by
  let U : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)
  have hUc : Convex ℝ U := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have h0 : (0 : ℝ × ℝ) ∈ U := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  let j : ↥U → Circle × Icc (0 : ℝ) 1 := fun u =>
    (p₀.1 * Circle.exp (u : ℝ × ℝ).1,
      ⟨1 / 2 + (u : ℝ × ℝ).2, by linarith [u.2.2.1], by linarith [u.2.2.2]⟩)
  let φ : C(↥U, X) := ⟨e ∘ j, he.continuous.comp (by fun_prop)⟩
  have hjo : IsOpenMap j := by
    intro s hs
    let g : ℝ × ℝ → Circle × ℝ := fun u => (p₀.1 * Circle.exp u.1, 1 / 2 + u.2)
    have hg : IsOpenMap g :=
      ((Homeomorph.mulLeft p₀.1).isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap).prodMap
        (Homeomorph.addLeft (1 / 2 : ℝ)).isOpenMap
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have heq : j '' s = Prod.map id Subtype.val ⁻¹' (g '' (Subtype.val '' s)) := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, hq⟩
        have hq : ((p₀.1 * Circle.exp (u : ℝ × ℝ).1, 1 / 2 + (u : ℝ × ℝ).2) : Circle × ℝ) =
            (q.1, (q.2 : ℝ)) := hq
        exact ⟨u, hu, Prod.ext (Prod.mk.inj hq).1 (Subtype.ext (Prod.mk.inj hq).2)⟩
    rw [heq]
    exact (hg _ (hU.isOpenMap_subtype_val s hs)).preimage (by fun_prop)
  have hjm : range j ⊆ {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    rintro _ ⟨u, rfl⟩
    exact ⟨show 0 < 1 / 2 + (u : ℝ × ℝ).2 by linarith [u.2.2.1],
      show 1 / 2 + (u : ℝ × ℝ).2 < 1 by linarith [u.2.2.2]⟩
  have hφo : IsOpenEmbedding φ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap φ.continuous ?_ fun s hs => ?_
    · refine he.injective.comp fun u u' h => Subtype.ext (Prod.ext ?_ ?_)
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (congrArg Prod.fst h))
        have h1 := u.2.1
        have h2 := u'.2.1
        have hpi := Real.pi_gt_three
        have hm1 : (m : ℝ) < 1 := by nlinarith [h1.2, h2.1]
        have hm2 : (-1 : ℝ) < m := by nlinarith [h1.1, h2.2]
        obtain rfl : m = 0 := by
          have : m < 1 := by exact_mod_cast hm1
          have : -1 < m := by exact_mod_cast hm2
          omega
        simpa using hm
      · have := congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) h
        simpa [j] using this
    · obtain ⟨T, hT, hTs⟩ := he.isInducing.isOpen_iff.1 (hjo s hs)
      have : φ '' s = T ∩ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
        rw [show φ '' s = e '' (j '' s) from (image_image e j s).symm, ← hTs,
          inter_comm, ← image_inter_preimage, inter_eq_right.2]
        rw [hTs]
        exact (image_subset_range j s).trans hjm
      rw [this]
      exact hT.inter hopen
  have hφ0 : φ ⟨0, h0⟩ = e p₀ := by
    show e (j ⟨0, h0⟩) = _
    refine congrArg e (Prod.ext (by simp [j]) (Subtype.ext ?_))
    show (1 / 2 : ℝ) + 0 = p₀.2
    rw [hp₀, add_zero]
  rw [← hφ0]
  exact exists_box_of_convex hUc hφo h0
    (fun u => (hside (j u)).2.trans
      (by show 1 / 2 ≤ 1 / 2 + _ ↔ _; exact le_add_iff_nonneg_right _))
    fun u => (hside (j u)).1.trans (by show 1 / 2 + _ ≤ 1 / 2 ↔ _; exact add_le_iff_nonpos_right _)

end StableMappingClass
