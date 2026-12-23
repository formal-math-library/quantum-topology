/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.BasePoints
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Chain
import Canon.Lemmas.Supplements.GraphHQFT.Identity.CollarParts
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Junctions
import Canon.Lemmas.Supplements.GraphHQFT.Identity.ManifoldGluing

/-!
# Composites with cylinders

A coloured `G`-cobordism whose arcs end in small squares on a surface is, with inserted coupons, the
composite of itself and the cylinder over this surface.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_composite₀`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.exists_composite₁`: this for the incoming and for the
  outgoing surface.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB Manifold
open FurtherTheorems.GraphHQFT (inward inward_mem)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Two maps to a finite set that cover it and are not larger are jointly bijective. -/
theorem bijective_elim {α β : Type*} [Finite α] [Finite β] {n : ℕ} {u : α → Fin n} {v : β → Fin n}
    (h : ∀ i, i ∈ range u ∨ i ∈ range v) (hn : Nat.card α + Nat.card β = n) :
    Function.Bijective (Sum.elim u v) := by
  refine Function.Surjective.bijective_of_nat_card_le (fun i => ?_) ?_
  · rcases h i with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨.inl a, ha⟩, ⟨.inr b, hb⟩]
  · rw [Nat.card_sum, hn, Nat.card_fin]

namespace ColouredSurface.EndIso

variable {M N N' : ColouredSurface S φ} {P : ColouredCobordism N N'} {o : Bool}
  {f : M.EndIso P.toColouredXGraph o} {r : M.marks → ℝ} {hr : M.AreSizes fun a => 3 * r a}
  {c : f.Collar fun a => M.tile a (r a)} {A : Finset M.marks} (B : Beaded hr c A) {n : ℕ}
  (e : M.marks ≃ Fin n)
  {stub : Fin n → Fin B.graph.arcs} (hs : ∀ i p, B.graph.arc (stub i) p =
    P.graph.arc (f.tip (e.symm i)).1
      (p.1, fromTip (f.tip (e.symm i)).2 (c.height ∘ stubHeight) p.2.1, p.2.2))

include hs in
/-- The arcs are the short arcs at the marked points and the rests of the arcs of `P`. -/
theorem Beaded.mem_range (i : Fin B.graph.arcs) : i ∈ range stub ∨ i ∈ range B.core := by
  refine (B.exists_arc i).symm.imp_left fun ⟨a, _, ha⟩ => ⟨e a, ?_⟩
  by_contra h
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  refine (B.graph.arc_disjoint _ _ h).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hp) ?_
  rw [hs, ha, e.symm_apply_apply]

theorem Beaded.arcs_eq_add (e : M.marks ≃ Fin n) (hA : ∀ a, a ∈ A) :
    B.graph.arcs = n + P.graph.arcs := by
  have := Fintype.ofEquiv _ e.symm
  rw [B.arcs_eq, Finset.eq_univ_iff_forall.2 hA, Finset.card_univ, Fintype.card_congr e,
    Fintype.card_fin, add_comm]

theorem Beaded.coupons_eq_add [Finite M.marks] (hA : ∀ a, a ∈ A) :
    B.graph.coupons = Nat.card M.marks + P.graph.coupons := by
  have := Fintype.ofFinite M.marks
  rw [B.coupons_eq, Finset.eq_univ_iff_forall.2 hA, Finset.card_univ, Nat.card_eq_fintype_card,
    add_comm]

/-- The coupons are those at the marked points and those of `P`. -/
theorem Beaded.mem_range_coupon {bead : M.marks → Fin B.graph.coupons}
    (hb : ∀ a, B.graph.coupon (bead a) = beadBox hr c a) (i : Fin B.graph.coupons) :
    i ∈ range bead ∨ i ∈ range B.old := by
  refine (B.exists_coupon i).symm.imp_left fun ⟨a, _, ha⟩ => ⟨a, ?_⟩
  by_contra h
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  refine (B.graph.coupon_disjoint _ _ h).ne_of_mem (mem_image_of_mem _ hp)
    (mem_image_of_mem _ hp) ?_
  rw [hb, ha]

theorem Beaded.notMem_range_old {a : M.marks} {d : Fin B.graph.coupons}
    (hb : B.graph.coupon d = beadBox hr c a) : d ∉ range B.old := by
  rintro ⟨d', rfl⟩
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  refine beadBox_notMem_coupon hr c a hp d' ⟨_, hp, ?_⟩
  rw [← hb, B.coupon_old]

variable {D : c.Push} {g : P.mapClass.Rep}

/-- The push fixes the base points. -/
theorem image_points {T : M.marks → ℝ × ℝ → M.M} {c : f.Collar T} (D : c.Push) :
    D.toFun '' P.points = P.points :=
  (image_congr fun w hw => D.toFun_of_notMem w fun ⟨q, hq⟩ =>
    c.notMem_points q.1 q.2 (hq.symm ▸ hw)).trans (image_id _)

/-- The slide fixes the coupons of `P`. -/
theorem slide_copy_coupon {T : M.marks → ℝ × ℝ → M.M} {c : f.Collar T} {D : c.Push}
    {Γ : RibbonGraph P.space} {F : P.Refined Γ} {h : F.toFiner.graph.mapClass.Rep}
    {H : GGraph.Slide F.map g h} (hH : ∀ s w, (H.toFun (s, w) : P.space.W) = D.slide (σ s, w))
    (d : Fin P.graph.coupons) (s : I) :
    H.toFun (s, Γ.copy (.inr (F.old d))) = P.graph.copy (.inr d) := by
  have hp : ((1 / 2, 1 / 2, 1) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have h₁ : (Γ.copy (.inr (F.old d)) : P.space.W) = P.graph.copy (.inr d) := F.coupon_old d hp
  refine Subtype.ext ((hH _ _).trans ?_)
  rw [h₁]
  exact D.slide_of_notMem _ _ fun ⟨q, hq⟩ => c.notMem_coupon q.1 q.2 d ⟨_, hp, hq.symm⟩

/-- The maps off both parts match where the parts meet. -/
theorem map_eq_of_eq (D : c.Push) {hr' : M.AreSizes r} {hf : f.EndsIn fun a => M.tile a (r a)}
    {j : M.bare.cylinderCobordism.W → P.space.W}
    (hj : ∀ t m, j (M.bare.slice t m) = c.map (halfLineMk (inward o t), m))
    {g' : (M.cylinderGraph hr' e).mapClass.Rep}
    (hg' : ∀ w, g'.1.1 w = g.1.1 ((f.cylinderMap hr' hf e).map w))
    (w : ↥(M.cylinderGraph hr' e).graph.supportᶜ) (w' : ↥P.graph.supportᶜ)
    (h : j w.1 = D.toFun w') : g'.1.1 w = g.1.1 w' := by
  let q := pair (M := M.bare) w.1
  have h₁ : j w.1 = c.map (halfLineMk (inward o q.1), q.2) := hj q.1 q.2
  have h₂ := inward_mem (e := o) q.1.2
  refine (hg' w).trans (congrArg g.1.1 (Subtype.ext ?_))
  rw [← D.slide_toFun w', ← h, h₁]
  exact (D.slide_low _ _ ((halfLineCoord_mk_of_nonneg h₂.1).trans_le h₂.2)).symm

end ColouredSurface.EndIso

namespace ColouredCobordism

open ColouredSurface.EndIso
open Precolouring.Over (Matches.carries matches_cylinder matches_refl)

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N) {n : ℕ}

section

variable {r : M.marks → ℝ} (hr : M.AreSizes fun a => 3 * r a) (hr' : M.AreSizes r)
  (e : M.marks ≃ Fin n)

include hr

theorem exists_composite₀ (hf : P.source.EndsIn fun a => M.tile a (r a)) :
    ∃ Q, P.SameMorphism Q ∧ Nonempty ((M.cylinder hr' e).Composite P Q) := by
  obtain ⟨c⟩ := nonempty_collar hf
  obtain ⟨D⟩ := c.nonempty_push
  let _ := Fintype.ofEquiv _ e.symm
  obtain ⟨B, ⟨F⟩⟩ := exists_refined hr P c Finset.univ
  obtain ⟨E, hE₀, hE₁, -, -⟩ := P.exists_gluing₀ hr' e D
  obtain ⟨g⟩ : Nonempty P.mapClass.Rep := (Quotient.exists_rep P.mapClass).elim fun g hg => ⟨g, hg⟩
  obtain ⟨h, H, hH⟩ := D.exists_slide F g
  obtain ⟨g', hg'⟩ := exists_cylinderRep hr' hf e g
  choose b d h₁ h₂ h₃ using fun a => B.exists_bead a (Finset.mem_univ a)
  have hs : ∀ i p, B.graph.arc (b (e.symm i)) p = _ := fun i => h₁ (e.symm i)
  have K₀ := B.follows_stub hH hr' hf e hs hg'
  have K₁ := B.follows_core hH
  have I₀ := B.isPart_stub hH hr' hf e hs (j := E.j₀) hE₀ hg' (fun d => d.elim0)
  have I₁ := B.isPart_core hH Finset.mem_univ hE₁
  refine ⟨F.toCobordism, F.same, ⟨{
    toManifoldGluing := E
    gluedMap := h
    part₀ := .ofSlide F.homs (P.source.cylinderOver hr' hf e) K₀ E.isClosedEmbedding₀ E.contMDiff₀
      E.isPreserving₀ (keepsBoundary_gluing₀ E) (mapsTo_empty _ _) I₀ (fun {_ _ d} => d.elim0)
    part₁ := F.oldPart K₁ E.isClosedEmbedding₁ E.contMDiff₁ E.isPreserving₁
      (keepsBoundary_gluing₁ E) (hE₁ ▸ mapsTo_iff_image_subset.2 (image_points D).le) I₁
      (slide_copy_coupon hH)
    map_eq := fun w w' h => map_eq_of_eq e D hE₀ hg' w w'
      (h.trans (congrFun hE₁ w'.1))
    junction := fun a => F.junction (matches_cylinder P.source hr' hf e)
      (matches_refl P.source) K₀ K₁ E _ _ _ _ _ I₀ _ _ _ _ _ _ I₁ _ a
      (B.old_eq F ▸ B.notMem_range_old (h₂ a)) ((h₃ a false).trans ?_) ((h₃ a true).trans rfl)
      (fun t ht => ?_) (fun t ht => ?_)
    bijective_arc := ?_
    bijective_coupon := ?_
    points_eq := ?_
    source_eq := ?_
    target_eq := ?_ }⟩⟩
  · refine (if_pos rfl).symm ▸ congrArg (fun a => [a]) (Prod.ext ?_ ?_)
    · exact congrArg b (e.symm_apply_apply a).symm
    · show (!(P.source.tip a).2) = (M.sign a == true)
      rw [P.source.sign_eq]
      cases (P.source.tip a).2 <;> rfl
  · obtain ⟨t', ht', h⟩ := exists_beadBox_eq_slice hr e hr' hE₀ a
      ⟨ht.1, ht.2.trans (by norm_num)⟩ ht.2
    exact ⟨t', ht', fun z hz => (congrFun (h₂ a) _).trans (h z hz)⟩
  · obtain ⟨t', ht', h⟩ := exists_beadBox_eq_push hr D a
      ⟨le_trans (by norm_num) ht.1, ht.2⟩ ht.1
    exact ⟨t', ht', fun z hz => (congrFun (h₂ a) _).trans ((h z hz).trans (congrFun hE₁ _).symm)⟩
  · exact bijective_elim (B.mem_range e hs) (by
      simp only [Nat.card_fin]; exact (B.arcs_eq_add e Finset.mem_univ).symm)
  · refine bijective_elim (fun i => (B.mem_range_coupon h₂ i).imp_right ?_) ?_
    · rw [← B.old_eq F]
      exact fun ⟨d, hd⟩ => ⟨.inr d, hd⟩
    · simp only [Nat.card_sum, Nat.card_fin]
      exact (congrArg _ (zero_add _)).trans (B.coupons_eq_add Finset.mem_univ).symm
  · refine ⟨∅, empty_subset _, ?_⟩
    rw [union_empty, hE₁]
    exact ((congrArg (· ∪ _) (image_empty _)).trans ((empty_union _).trans
      (image_points D))).symm
  · refine Matches.carries
      (matches_cylinder P.source hr' hf e) F.isPulled_source K₀ _ _ _ _ _ I₀ _ fun m => ?_
    exact (F.isPulled_source.1 m).trans ((c.map_zero m).symm.trans (hE₀ ⊥ m).symm)
  · refine Matches.carries (matches_refl P.target)
      F.isPulled_target K₁ _ _ _ _ _ I₁ _ fun m => ?_
    exact (F.isPulled_target.1 m).trans ((D.toFun_endIncl _).symm.trans (congrFun hE₁ _).symm)

end

variable {r : N.marks → ℝ} (hr : N.AreSizes fun a => 3 * r a) (hr' : N.AreSizes r)
  (e : N.marks ≃ Fin n)

include hr

theorem exists_composite₁ (hf : P.target.EndsIn fun a => N.tile a (r a)) :
    ∃ Q, P.SameMorphism Q ∧ Nonempty (P.Composite (N.cylinder hr' e) Q) := by
  obtain ⟨c⟩ := nonempty_collar hf
  obtain ⟨D⟩ := c.nonempty_push
  let _ := Fintype.ofEquiv _ e.symm
  obtain ⟨B, ⟨F⟩⟩ := exists_refined hr P c Finset.univ
  obtain ⟨E, hE₀, hE₁, -, -⟩ := P.exists_gluing₁ hr' e D
  obtain ⟨g⟩ : Nonempty P.mapClass.Rep := (Quotient.exists_rep P.mapClass).elim fun g hg => ⟨g, hg⟩
  obtain ⟨h, H, hH⟩ := D.exists_slide F g
  obtain ⟨g', hg'⟩ := exists_cylinderRep hr' hf e g
  choose b d h₁ h₂ h₃ using fun a => B.exists_bead a (Finset.mem_univ a)
  have hs : ∀ i p, B.graph.arc (b (e.symm i)) p = _ := fun i => h₁ (e.symm i)
  have K₀ := B.follows_stub hH hr' hf e hs hg'
  have K₁ := B.follows_core hH
  have I₀ := B.isPart_stub hH hr' hf e hs (j := E.j₁) hE₁ hg' (fun d => d.elim0)
  have I₁ := B.isPart_core hH Finset.mem_univ hE₀
  refine ⟨F.toCobordism, F.same, ⟨{
    toManifoldGluing := E
    gluedMap := h
    part₀ := F.oldPart K₁ E.isClosedEmbedding₀ E.contMDiff₀ E.isPreserving₀
      (keepsBoundary_gluing₀ E) (hE₀ ▸ mapsTo_iff_image_subset.2 (image_points D).le) I₁
      (slide_copy_coupon hH)
    part₁ := .ofSlide F.homs (P.target.cylinderOver hr' hf e) K₀ E.isClosedEmbedding₁ E.contMDiff₁
      E.isPreserving₁ (keepsBoundary_gluing₁ E) (mapsTo_empty _ _) I₀ (fun {_ _ d} => d.elim0)
    map_eq := fun w w' h => (map_eq_of_eq e D hE₁ hg' w' w
      (h.symm.trans (congrFun hE₀ w.1))).symm
    junction := fun a => F.junction (matches_refl P.target)
      (matches_cylinder P.target hr' hf e) K₁ K₀ E _ _ _ _ _ I₁ _ _ _ _ _ _ I₀ _ a
      (B.old_eq F ▸ B.notMem_range_old (h₂ a)) ((h₃ a false).trans rfl) ((h₃ a true).trans ?_)
      (fun t ht => ?_) (fun t ht => ?_)
    bijective_arc := ?_
    bijective_coupon := ?_
    points_eq := ?_
    source_eq := ?_
    target_eq := ?_ }⟩⟩
  · refine (if_pos rfl).symm ▸ congrArg (fun a => [a]) (Prod.ext ?_ ?_)
    · exact congrArg b (e.symm_apply_apply a).symm
    · show (!(P.target.tip a).2) = (N.sign a == false)
      rw [P.target.sign_eq]
      cases (P.target.tip a).2 <;> rfl
  · obtain ⟨t', ht', h⟩ := exists_beadBox_eq_push hr D a
      ⟨ht.1, ht.2.trans (by norm_num)⟩ (by show 1 / 2 ≤ 1 - t; linarith [ht.2])
    exact ⟨t', ht', fun z hz => (congrFun (h₂ a) _).trans ((h z hz).trans (congrFun hE₀ _).symm)⟩
  · obtain ⟨t', ht', h⟩ := exists_beadBox_eq_slice hr e hr' hE₁ a
      ⟨le_trans (by norm_num) ht.1, ht.2⟩ (by show 1 - t ≤ 1 / 2; linarith [ht.1])
    exact ⟨t', ht', fun z hz => (congrFun (h₂ a) _).trans (h z hz)⟩
  · exact bijective_elim (fun i => (B.mem_range e hs i).symm) (by
      simp only [Nat.card_fin]; exact (add_comm _ _).trans (B.arcs_eq_add e Finset.mem_univ).symm)
  · refine bijective_elim (fun i => (B.mem_range_coupon h₂ i).imp_right ?_) ?_
    · rw [← B.old_eq F]
      exact fun ⟨d, hd⟩ => ⟨.inl d, hd⟩
    · simp only [Nat.card_sum, Nat.card_fin]
      exact (congrArg _ (add_zero _)).trans (B.coupons_eq_add Finset.mem_univ).symm
  · refine ⟨∅, empty_subset _, ?_⟩
    rw [union_empty, hE₀]
    exact ((congrArg (_ ∪ ·) (image_empty _)).trans ((union_empty _).trans
      (image_points D))).symm
  · refine Matches.carries (matches_refl P.source)
      F.isPulled_source K₁ _ _ _ _ _ I₁ _ fun m => ?_
    exact (F.isPulled_source.1 m).trans ((D.toFun_endIncl _).symm.trans (congrFun hE₀ _).symm)
  · refine Matches.carries
      (matches_cylinder P.target hr' hf e) F.isPulled_target K₀ _ _ _ _ _ I₀ _ fun m => ?_
    exact (F.isPulled_target.1 m).trans ((c.map_zero m).symm.trans ((congrArg
      (fun t => c.map (halfLineMk t, m)) (sub_self 1).symm).trans (hE₁ ⊤ m).symm))

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
