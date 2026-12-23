import Canon.Skein.RogerYang.Simple
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Reduced multicurves

The reduced multicurves of Moon and Wong are the embeddings of finitely many circles and closed
intervals in the closed surface in which no circle is a trivial loop or a puncture loop. They are
the vertically framed links with `Skein.RogerYang.IsEssentialParam`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {L : Link V} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The cores of the bands of a link project injectively to the closed surface exactly when they
project to an embedding of circles and closed intervals. -/
theorem injOn_iff_isEmbedding (hp : IsLinkParam V c a) :
    InjOn Prod.fst ((⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ↔
      ∃ α : (Fin n × UnitAddCircle) ⊕ (Fin m × Icc (0 : ℝ) 1) → Sbar, IsEmbedding α ∧
        (∀ i (s : ℝ), α (.inl (i, s)) = (c i (s, 0)).1) ∧
          ∀ j t, α (.inr (j, t)) = (a j (t, 0)).1 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hr (t : Icc (0 : ℝ) 1) : ((t : ℝ), (0 : ℝ)) ∈ bandRect := ⟨t.2, by norm_num, by norm_num⟩
  have hper (i) : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hp.1.2.1 i s 0
  have hk (s s' : ℝ) : (s : UnitAddCircle) = s' ↔ ∃ k : ℤ, s' = s + k := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact exists_congr fun k => by rw [zsmul_one]; constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hl (i s) : c i (s, 0) ∈ (⋃ i, range fun s => c i (s, 0)) ∪
        ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := .inl (mem_iUnion.2 ⟨i, s, rfl⟩)
    have ha (j) (t : Icc (0 : ℝ) 1) : a j (t, 0) ∈ (⋃ i, range fun s => c i (s, 0)) ∪
        ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := .inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩)
    have hd (i s j) (t : Icc (0 : ℝ) 1) : c i (s, 0) ≠ a j (t, 0) := fun e =>
      disjoint_left.1 hp.2.2.2.2.2.2.2.2 ⟨i, s, 0, h0, rfl⟩
        (e ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ (hr t)⟩)
    refine ⟨Sum.elim (fun p => ((hper p.1).lift p.2).1) fun p => (a p.1 (p.2, 0)).1,
      (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, fun i s => rfl, fun j t => rfl⟩
    · refine Continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
        (continuous_prod_of_discrete_left.2 fun j => ?_)
      · have h1 : Continuous fun s => c i (s, 0) :=
          (hp.1.1 i).continuous.comp (continuous_id.prodMk continuous_const)
        have h2 : Continuous (hper i).lift := h1.quotient_liftOn' _
        exact continuous_fst.comp h2
      · exact continuous_fst.comp ((hp.2.2.1 j).continuousOn.comp_continuous
          (continuous_subtype_val.prodMk continuous_const) hr)
    · rintro (⟨i, ⟨s⟩⟩ | ⟨j, t⟩) (⟨i', ⟨s'⟩⟩ | ⟨j', t'⟩) e
      · obtain ⟨rfl, -, hs⟩ := hp.1.2.2.2.1 i i' _ _ _ _ h0 h0 (h (hl i s) (hl i' s') e)
        exact congrArg (fun z => Sum.inl (i, z)) ((hk s s').2 hs)
      · exact absurd (h (hl i s) (ha j' t') e) (hd _ _ _ _)
      · exact absurd (h (hl i' s') (ha j t) e.symm) (hd _ _ _ _)
      · obtain ⟨rfl, ht⟩ := hp.2.2.2.2.1 j j' _ (hr t) _ (hr t') (h (ha j t) (ha j' t') e)
        rw [Subtype.ext (congrArg Prod.fst ht)]
  · rintro ⟨α, hα, hc, ha⟩
    have key : ∀ x ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
        (∃ i s, c i (s, 0) = x) ∨ ∃ j, ∃ t : Icc (0 : ℝ) 1, a j (t, 0) = x := by
      rintro x (hx | hx)
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
        exact .inl ⟨i, s, hs⟩
      · obtain ⟨j, t, ht, hs⟩ := mem_iUnion.1 hx
        exact .inr ⟨j, ⟨t, ht⟩, hs⟩
    intro x hx y hy e
    obtain ⟨i, s, rfl⟩ | ⟨j, t, rfl⟩ := key x hx <;>
      obtain ⟨i', s', rfl⟩ | ⟨j', t', rfl⟩ := key y hy
    all_goals simp only [← hc, ← ha, hα.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at e
    · obtain ⟨rfl, e⟩ := e
      obtain ⟨k, rfl⟩ := (hk s s').1 e
      simpa using ((hper i).int_mul k s).symm
    · obtain ⟨rfl, rfl⟩ := e
      rfl

/-- **Reduced multicurves.** A link with the given bands is a reduced multicurve exactly when its
bands are vertical, their cores project to an embedding of circles and closed intervals in the
closed surface, and every disc in the closed surface that is bounded by one of the circles has more
than one puncture inside. -/
theorem isEssentialParam_iff_isEmbedding : IsEssentialParam L c a ↔
    (IsLinkParam V c a ∧ L.1 = bandSystemSet c a ∧
      (∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1) ∧
        ∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) ∧
      (∃ α : (Fin n × UnitAddCircle) ⊕ (Fin m × Icc (0 : ℝ) 1) → Sbar, IsEmbedding α ∧
        (∀ i (s : ℝ), α (.inl (i, s)) = (c i (s, 0)).1) ∧
          ∀ j t, α (.inr (j, t)) = (a j (t, 0)).1) ∧
      ∀ i, ∀ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d →
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) →
          1 < (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).encard := by
  constructor
  · rintro ⟨⟨hp, hL, hc, ha, -⟩, hi, hd⟩
    exact ⟨⟨hp, hL, hc, ha⟩, (injOn_iff_isEmbedding hp).1 hi, fun i d h h' =>
      one_lt_encard_iff_nontrivial.2 (not_subsingleton_iff.1 fun hs => hd i ⟨d, h, h', hs⟩)⟩
  · rintro ⟨⟨hp, hL, hc, ha⟩, hα, hd⟩
    have hi := (injOn_iff_isEmbedding hp).2 hα
    exact ⟨⟨hp, hL, hc, ha, fun x hx y hy h _ => hi hx hy h⟩, hi, fun i ⟨d, h, h', hs⟩ =>
      (not_subsingleton_iff.2 (one_lt_encard_iff_nontrivial.1 (hd i d h h'))) hs⟩

end Skein.RogerYang
