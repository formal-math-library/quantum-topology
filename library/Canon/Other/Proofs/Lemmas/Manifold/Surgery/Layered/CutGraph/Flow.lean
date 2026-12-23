import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CrossingChain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Descent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.FlowStep

/-!
# The graph of non-separating curves is simply connected by triangles

Two curves of an open set which do not separate it are near when they have the same points or
cross at most once. In a connected open set any two are joined by near ones, and a cycle of near
curves is filled by triangles of near curves: the surgery flow decreases the crossings with one
curve in general position until all curves are near it.

## Main definitions

* `Canon.NonseparatingCurve U`, `Canon.NonseparatingCurve.IsNear`.

## Main results

* `Canon.NonseparatingCurve.exists_isChain_isNear`: near curves join any two;
* `Canon.NonseparatingCurve.isTriangleHomotopic_isNear`: triangles fill every cycle.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The curves of an open set which do not separate it. -/
abbrev NonseparatingCurve (U : Set F) :=
  {γ : SimpleClosedCurve (𝓡 2) F // γ.range ⊆ U ∧ IsPreconnected (U \ γ.range)}

namespace NonseparatingCurve

variable {U : Set F}

/-- Curves with the same points, or which cross at most once. -/
def IsNear (a b : NonseparatingCurve U) : Prop :=
  a.1.range = b.1.range ∨ a.1.IsTransverse b.1 ∧ (a.1.range ∩ b.1.range).ncard ≤ 1

/-- Every curve is near itself. -/
lemma IsNear.refl (a : NonseparatingCurve U) : IsNear a a := .inl rfl

/-- Nearness is symmetric. -/
lemma IsNear.symm {a b : NonseparatingCurve U} (h : IsNear a b) : IsNear b a :=
  h.imp Eq.symm fun ⟨h₁, h₂⟩ => ⟨h₁.symm, inter_comm a.1.range b.1.range ▸ h₂⟩

/-- Disjoint curves are near. -/
lemma IsNear.of_disjoint {a b : NonseparatingCurve U} (h : Disjoint a.1.range b.1.range) :
    IsNear a b :=
  .inr ⟨SimpleClosedCurve.isTransverse_of_disjoint h, by
    rw [disjoint_iff_inter_eq_empty.1 h, ncard_empty]; exact Nat.zero_le _⟩

/-- General position to a curve: equal curves, or transverse ones with no common point on it. -/
private def IsGeneral (α : SimpleClosedCurve (𝓡 2) F) (a b : NonseparatingCurve U) : Prop :=
  a = b ∨ a.1.IsTransverse b.1 ∧ Disjoint (a.1.range ∩ b.1.range) α.range

private lemma IsGeneral.symm {α : SimpleClosedCurve (𝓡 2) F} {a b : NonseparatingCurve U}
    (h : IsGeneral α a b) : IsGeneral α b a :=
  h.imp Eq.symm fun ⟨h₁, h₂⟩ => ⟨h₁.symm, inter_comm a.1.range b.1.range ▸ h₂⟩

/-- A list of vertices is pushed off to its image under a map to neighbours. -/
private lemma isTriangleHomotopic_map {V : Type*} {R : V → V → Prop} (hrefl : ∀ a, R a a)
    (f : V → V) : ∀ (x : V) (l : List V),
      (x :: l).IsChain (fun a b => R a b ∧ R a (f b) ∧ R (f a) (f b)) →
      (∀ a ∈ x :: l, R a (f a) ∧ R (f a) a) →
      IsTriangleHomotopic R (x :: l) (x :: ((x :: l).map f ++ [(x :: l).getLast (by simp)])) := by
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ hf
    obtain ⟨h₁, h₂⟩ := hf x (by simp)
    exact (IsTriangleHomotopic.dup [] [] x).symm.trans
      (IsTriangleHomotopic.cut [] [] h₁ h₂ (hrefl x)).symm
  | cons b t ih =>
    intro hc hf
    obtain ⟨⟨hxb, hxfb, hfxb⟩, hbt⟩ := List.isChain_cons_cons.1 hc
    have h := (ih b hbt fun a ha => hf a (List.mem_cons_of_mem _ ha)).context [x] []
    simp only [List.cons_append, List.nil_append, List.append_nil] at h
    refine h.trans ?_
    rw [List.getLast_cons (List.cons_ne_nil b t)]
    refine (IsTriangleHomotopic.cut [] _ hxb (hf b (by simp)).1 hxfb).trans ?_
    exact (IsTriangleHomotopic.cut [] _ (hf x (by simp)).1 hfxb hxfb).symm

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A curve has parallels avoiding finitely many points, transverse to given curves, and near
those near it. -/
private lemma exists_near_parallel (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (v : NonseparatingCurve U) {W : Set (NonseparatingCurve U)} (hW : W.Finite) {P : Set F}
    (hP : P.Finite) :
    ∃ v' : NonseparatingCurve U, Disjoint v'.1.range v.1.range ∧ Disjoint v'.1.range P ∧
      ∀ w ∈ W, v'.1.IsTransverse w.1 ∧ (IsNear v w → IsNear v' w) := by
  obtain ⟨f, hf, hf0, hfU⟩ := exists_annularBand_subset o hU v.2.1
  have := hW.to_subtype
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ w ∈ W, v.1.IsTransverse w.1 →
      ((hf.parallel c).range ∩ w.1.range).ncard = (v.1.range ∩ w.1.range).ncard :=
    (eventually_all_finite hW).2 fun w _ => by
      by_cases h : v.1.IsTransverse w.1
      · filter_upwards [hf.eventually_ncard_eq o (g := w.1) (hf0.symm ▸ h)] with c hc _
        rw [hc.2, hf0]
      · exact .of_forall fun c h' => absurd h' h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨c, hc0, hc, hcP, hct⟩ := hf.exists_parallel_avoiding (fun w : W => w.1.1) hP
    (p := fun c => |c| < ε) hε fun c hc => by rw [abs_of_pos hc.1]; exact hc.2
  have hn : IsPreconnected (U \ (hf.parallel c).range) :=
    (IsCrossingChainIn.parallel o hU hf hfU 0 c).isPreconnected_diff o hU (hf0.symm ▸ v.2.2)
  have hd : Disjoint (hf.parallel c).range v.1.range := hf0 ▸ disjoint_left.2 fun x h h' =>
    hc0 ((hf.mem_range_parallel_iff.1 h).2.symm.trans (hf.mem_range_parallel_iff.1 h').2)
  refine ⟨⟨hf.parallel c, range_subset_iff.2 fun t => hfU (mem_range_self _), hn⟩, hd, hcP,
    fun w hw => ⟨hct ⟨w, hw⟩, fun h => ?_⟩⟩
  rcases h with h | ⟨h₁, h₂⟩
  · exact IsNear.of_disjoint (h ▸ hd)
  · exact .inr ⟨hct ⟨w, hw⟩,
      (hb (show dist c 0 < ε by simpa [Real.dist_eq] using hc) w hw h₁).trans_le h₂⟩

/-- The surgery flow towards a curve lowers the crossings of a chain in general position. -/
private lemma exists_trade (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) {α : NonseparatingCurve U} (s : List (NonseparatingCurve U))
    (_ : s.IsChain IsNear) (hS : ∀ x ∈ s, α.1.IsTransverse x.1)
    (hP : ∀ x ∈ s, ∀ y ∈ s, IsGeneral α.1 x y)
    (hμ : ∃ x ∈ s, 1 < (α.1.range ∩ x.1.range).ncard) :
    ∃ z ∈ s, ∀ a ∈ s, ∀ b ∈ s, IsNear a z → IsNear z b →
      ∃ p ∈ {x : NonseparatingCurve U | α.1.IsTransverse x.1},
      ∃ q ∈ {x : NonseparatingCurve U | α.1.IsTransverse x.1},
        (α.1.range ∩ p.1.range).ncard < (α.1.range ∩ z.1.range).ncard ∧
        (α.1.range ∩ q.1.range).ncard < (α.1.range ∩ z.1.range).ncard ∧
        IsNear z p ∧ IsNear z q ∧ IsNear p q ∧ IsNear a p ∧ IsNear q b ∧
        IsGeneral α.1 p q ∧ ∀ c ∈ s, IsGeneral α.1 p c ∧ IsGeneral α.1 q c := by
  obtain ⟨x₀, hx₀, hμ₀⟩ := hμ
  obtain ⟨z', ⟨z, hz, rfl⟩, δ₀, δ₁, ht, hle, hoff, hδ, hchoice⟩ := exists_flow_step o hU hUc
    α.2.1 (s := (fun x : NonseparatingCurve U => x.1) '' {x | x ∈ s})
    (s.finite_toSet.image _) (forall_mem_image.2 fun x _ => x.2.1)
    (forall_mem_image.2 fun x _ => x.2.2) (forall_mem_image.2 hS)
    (forall_mem_image.2 fun x hx => forall_mem_image.2 fun y hy hne =>
      (hP x hx y hy).resolve_left fun h => hne (congrArg Subtype.val h))
    ⟨_, mem_image_of_mem _ hx₀, hμ₀⟩
  refine ⟨z, hz, fun a ha b hb haz hzb => ?_⟩
  have hclose : ∀ y ∈ s, IsNear y z →
      y.1 = z.1 ∨ (z.1.range ∩ y.1.range).ncard ≤ 1 := fun y hy h => by
    rcases hP y hy z hz with e | ⟨-, hd⟩
    · exact .inl (congrArg Subtype.val e)
    rcases h with e | ⟨-, h2⟩
    · rw [e, inter_self] at hd
      right
      rw [e, inter_self]
      exfalso
      have : (α.1.range ∩ z.1.range) = ∅ := disjoint_iff_inter_eq_empty.1 hd.symm
      have hlt := (hδ δ₀ (by simp)).2.2.1
      simp [this] at hlt
    · exact .inr (inter_comm y.1.range z.1.range ▸ h2)
  obtain ⟨p, hp, hap, hpn⟩ := hchoice a.1 (mem_image_of_mem _ ha) (hclose a ha haz)
  obtain ⟨q, hq, hbq, hqn⟩ := hchoice b.1 (mem_image_of_mem _ hb) (hclose b hb hzb.symm)
  obtain ⟨hpU, hpα, hpμ, hzp, hps⟩ := hδ p hp
  obtain ⟨hqU, hqα, hqμ, hzq, hqs⟩ := hδ q hq
  have hpq : (p = q) ∨ p.IsTransverse q ∧ (p.range ∩ q.range).ncard ≤ 1 ∧
      Disjoint (p.range ∩ q.range) α.1.range := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [.inl rfl, .inr ⟨ht, hle, hoff⟩,
      .inr ⟨ht.symm, inter_comm q.range p.range ▸ hle, inter_comm q.range p.range ▸ hoff⟩, .inl rfl]
  refine ⟨⟨p, hpU, hpn⟩, hpα, ⟨q, hqU, hqn⟩, hqα, hpμ, hqμ,
    .inr ⟨(hps _ (mem_image_of_mem _ hz)).1.symm, hzp⟩,
    .inr ⟨(hqs _ (mem_image_of_mem _ hz)).1.symm, hzq⟩,
    hpq.imp (congrArg SimpleClosedCurve.range) fun h => ⟨h.1, h.2.1⟩,
    .inr ⟨(hps _ (mem_image_of_mem _ ha)).1.symm, hap⟩,
    .inr ⟨(hqs _ (mem_image_of_mem _ hb)).1, inter_comm b.1.range q.range ▸ hbq⟩,
    hpq.imp (fun h => Subtype.ext h) fun h => ⟨h.1, h.2.2⟩,
    fun c hc => ⟨.inr (hps _ (mem_image_of_mem _ hc)), .inr (hqs _ (mem_image_of_mem _ hc))⟩⟩

/-- Near curves join any two curves which do not separate a connected open set. -/
theorem exists_isChain_isNear (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (a b : NonseparatingCurve U) :
    ∃ l, (a :: l).IsChain IsNear ∧ (a :: l).getLast (by simp) = b := by
  obtain ⟨α, hαb, -, hα⟩ := exists_near_parallel o hU b (finite_singleton a) finite_empty
  obtain ⟨l, hl, hlast⟩ := exists_isChain_of_descent (R := IsNear) (P := IsGeneral α.1)
    IsNear.refl IsNear.symm (fun _ => .inl rfl) (S := {x | α.1.IsTransverse x.1})
    (fun x => (α.1.range ∩ x.1.range).ncard) (o := α) (fun x hx h => .inr ⟨hx, h⟩)
    (exists_trade o hU hUc) a (hα a rfl).1
  refine ⟨l ++ [b], ?_, by simp⟩
  rw [← List.cons_append, List.isChain_append]
  refine ⟨hl, List.isChain_singleton b, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast (by simp)] at hx
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj hy
  rw [hlast]
  exact IsNear.of_disjoint hαb

/-- A cycle of near curves which are pairwise transverse is filled by triangles. -/
private lemma isTriangleHomotopic_of_transverse (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (a : NonseparatingCurve U) (l : List (NonseparatingCurve U))
    (hc : (a :: l).IsChain IsNear) (hlast : (a :: l).getLast (by simp) = a)
    (ht : ∀ x ∈ a :: l, ∀ y ∈ a :: l, x ≠ y → x.1.IsTransverse y.1) :
    IsTriangleHomotopic IsNear (a :: l) [a] := by
  set W := {x | x ∈ a :: l} with hWdef
  have hW : W.Finite := (a :: l).finite_toSet
  set P := ⋃ x ∈ W, ⋃ y ∈ W \ {x}, x.1.range ∩ y.1.range
  have hP : P.Finite := hW.biUnion fun x hx => hW.sdiff.biUnion fun y hy =>
    finite_inter_range o (ht x hx y hy.1 fun h => hy.2 h.symm)
  obtain ⟨α, -, hαP, hα⟩ := exists_near_parallel o hU a hW hP
  refine isTriangleHomotopic_of_descent (R := IsNear) (P := IsGeneral α.1)
    IsNear.refl IsNear.symm (fun _ => .inl rfl) IsGeneral.symm
    (S := {x | α.1.IsTransverse x.1}) (fun x => (α.1.range ∩ x.1.range).ncard) (o := α)
    (fun x hx h => .inr ⟨hx, h⟩) (exists_trade o hU hUc) a l hc hlast (fun x hx => (hα x hx).1)
    fun x hx y hy => ?_
  rcases eq_or_ne x y with h | h
  · exact .inl h
  · exact .inr ⟨ht x hx y hy h, disjoint_left.2 fun p hp hpα => disjoint_left.1 hαP hpα
      (mem_biUnion hx (mem_biUnion (show y ∈ W \ {x} from ⟨hy, fun e => h e.symm⟩) hp))⟩

/-- A cycle of near curves is filled by triangles. -/
theorem isTriangleHomotopic_isNear (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (a : NonseparatingCurve U) (l : List (NonseparatingCurve U))
    (hc : (a :: l).IsChain IsNear) (hlast : (a :: l).getLast (by simp) = a) :
    IsTriangleHomotopic IsNear (a :: l) [a] := by
  classical
  induction hn : {v | v ∈ a :: l ∧ ∃ w ∈ a :: l, w ≠ v ∧ ¬ v.1.IsTransverse w.1}.ncard
    using Nat.strong_induction_on generalizing a l with
  | h n ih =>
  by_cases hbad : ∀ x ∈ a :: l, ∀ y ∈ a :: l, x ≠ y → x.1.IsTransverse y.1
  · exact isTriangleHomotopic_of_transverse o hU hUc a l hc hlast hbad
  push Not at hbad
  obtain ⟨v, hv, w, hw, hvw, hnt⟩ := hbad
  -- the curve is replaced by a near parallel transverse to all
  obtain ⟨v', hd, -, hv'⟩ := exists_near_parallel o hU v (a :: l).finite_toSet finite_empty
  set f : NonseparatingCurve U → NonseparatingCurve U := fun y => if y = v then v' else y with hf
  have hff : ∀ y, IsNear y (f y) := fun y => by
    by_cases h : y = v
    · simp only [hf, if_pos h]
      exact h ▸ IsNear.of_disjoint hd.symm
    · simp only [hf, if_neg h]
      exact IsNear.refl y
  have hchain : (a :: l).IsChain fun x y => IsNear x y ∧ IsNear x (f y) ∧ IsNear (f x) (f y) := by
    refine hc.imp_of_mem_imp fun x y hx hy hxy => ?_
    have h₁ : IsNear x (f y) := by
      by_cases h : y = v
      · simp only [hf, if_pos h]
        exact ((hv' x hx).2 (h ▸ hxy.symm)).symm
      · simpa only [hf, if_neg h] using hxy
    refine ⟨hxy, h₁, ?_⟩
    by_cases h : x = v
    · by_cases h' : y = v
      · simp only [hf, if_pos h, if_pos h']
        exact IsNear.refl _
      · simp only [hf, if_pos h, if_neg h']
        exact (hv' y hy).2 (h ▸ hxy)
    · simpa only [hf, if_neg h] using h₁
  refine (isTriangleHomotopic_map IsNear.refl f a l hchain
    fun x _ => ⟨hff x, (hff x).symm⟩).trans ?_
  have hmap : IsTriangleHomotopic IsNear ((a :: l).map f) [f a] := by
    refine ih _ ?_ (f a) (l.map f) ?_ ?_ rfl
    · rw [← hn]
      refine ncard_lt_ncard ?_ (Set.Finite.subset (a :: l).finite_toSet fun x hx => hx.1)
      have hne : v' ≠ v := fun h => by
        have := hd
        rw [h, disjoint_self] at this
        exact (range_nonempty v.1.toFun).ne_empty this
      have hmem : ∀ {x}, x ∈ f a :: l.map f → x = v' ∨ x ∈ a :: l ∧ x ≠ v := fun {x} hx => by
        rw [← List.map_cons, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        by_cases h : y = v
        · exact .inl (if_pos h)
        · simp only [hf, if_neg h]
          exact .inr ⟨hy, h⟩
      refine (ssubset_iff_of_subset ?_).2 ⟨v, ⟨hv, w, hw, hvw.symm, hnt⟩, fun h => ?_⟩
      · rintro x ⟨hx, y, hy, hyx, hxy⟩
        rcases hmem hx with rfl | ⟨hx', -⟩ <;> rcases hmem hy with rfl | ⟨hy', -⟩
        · exact absurd rfl hyx
        · exact absurd (hv' y hy').1 hxy
        · exact absurd (hv' x hx').1.symm hxy
        · exact ⟨hx', y, hy', hyx, hxy⟩
      · rcases hmem h.1 with e | ⟨-, e⟩
        exacts [hne e.symm, e rfl]
    · rw [← List.map_cons, List.isChain_map]
      exact hchain.imp fun _ _ h => h.2.2
    · simp only [← List.map_cons, List.getLast_map, hlast]
  have h₂ := hmap.context [a] [(a :: l).getLast (by simp)]
  simp only [List.cons_append, List.nil_append] at h₂
  refine h₂.trans ?_
  rw [hlast]
  exact (IsTriangleHomotopic.cut [] [] (hff a) (hff a).symm (IsNear.refl a)).trans
    (IsTriangleHomotopic.dup [] [] a)

end NonseparatingCurve

end Canon

end
