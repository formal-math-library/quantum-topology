import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumLabelling
import Mathlib.Algebra.Group.Basic

/-!
# Labellings of tangle codes by meridians

A labelling gives each slot and end of an unoriented tangle code the meridian of the strand run
away from that place into the crossing, or out of the disc at an end, so that the two ends of an
edge get inverse values. At a crossing the upper strand keeps its meridian and the four values
multiply to one anticlockwise. For codes without free circles these are the homomorphisms of the
knot group, whatever the orientation.

A set of end values describes a tangle when it holds exactly the end values of labellings and
each comes from one labelling only. Renumbering, juxtaposition, sums and joins act on such sets.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.HasEndValues.sum`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' : ℕ} {G : Type*} [Group G]

/-- The relations of meridians at a crossing, anticlockwise from a lower slot. -/
def MeridianRule (v : Fin 4 → G) : Prop :=
  v 3 = (v 1)⁻¹ ∧ v 2 = (v 1)⁻¹ * (v 0)⁻¹ * v 1

/-- A labelling by meridians: inverse values along every edge and the relations at every
crossing. -/
structure IsMeridianLabelling (D : UnorientedVirtualTangleDiagram b) (f : D.Place → G) : Prop where
  edge : ∀ x, f (D.edge x) = (f x)⁻¹
  rule : ∀ c, MeridianRule fun s => f (inl (c, s))

/-- `E` holds exactly the values at the ends of labellings, and those determine the labelling. -/
structure HasEndValues (D : UnorientedVirtualTangleDiagram b) (E : Set (Fin b → G)) : Prop where
  mem_iff : ∀ e, e ∈ E ↔ ∃ f, D.IsMeridianLabelling f ∧ f ∘ inr = e
  ext : ∀ {f f' : D.Place → G}, D.IsMeridianLabelling f → D.IsMeridianLabelling f' →
    f ∘ inr = f' ∘ inr → f = f'

namespace HasEndValues

variable {T : UnorientedVirtualTangleDiagram b} {S : UnorientedVirtualTangleDiagram b'}
  {E E' : Set (Fin b → G)} {F : Set (Fin b' → G)}

theorem congr (h : T.HasEndValues E) (hE : ∀ e, e ∈ E ↔ e ∈ E') : T.HasEndValues E' :=
  Set.ext hE ▸ h

theorem mem (h : T.HasEndValues E) {f : T.Place → G} (hf : T.IsMeridianLabelling f) :
    f ∘ inr ∈ E :=
  (h.mem_iff _).2 ⟨f, hf, rfl⟩

/-- Renumbering the ends. -/
theorem renumberEnds (h : T.HasEndValues E) (σ : Fin b ≃ Fin b') :
    (T.renumberEnds σ).HasEndValues {e | e ∘ σ ∈ E} := by
  set φ := Equiv.sumCongr (Equiv.refl (Fin T.numCrossings × Fin 4)) σ
  have hpull : ∀ {f : (T.renumberEnds σ).Place → G}, (T.renumberEnds σ).IsMeridianLabelling f →
      T.IsMeridianLabelling (f ∘ φ) := fun {f} hf => by
    refine ⟨fun x => ?_, hf.rule⟩
    have h := hf.edge (φ x)
    change f (φ.permCongr T.edge (φ x)) = _ at h
    rw [Equiv.permCongr_apply, φ.symm_apply_apply] at h
    exact h
  refine ⟨fun e => ⟨fun he => ?_, ?_⟩, fun {f f'} hf hf' hff' => ?_⟩
  · obtain ⟨g, hg, hge⟩ := (h.mem_iff _).1 he
    refine ⟨fun x : (Fin T.numCrossings × Fin 4) ⊕ Fin b' => g (φ.symm x),
      ⟨fun x => ?_, hg.rule⟩, funext fun i => ?_⟩
    · exact (congrArg g (φ.symm_apply_apply _)).trans (hg.edge _)
    · exact (congrFun hge (σ.symm i)).trans (congrArg e (σ.apply_symm_apply i))
  · rintro ⟨f, hf, rfl⟩
    exact h.mem (hpull hf)
  · exact φ.surjective.injective_comp_right (h.ext (hpull hf) (hpull hf')
      (funext fun i => congrFun hff' (σ i)))

/-- Two codes drawn apart. -/
theorem juxtapose (hT : T.HasEndValues E) (hS : S.HasEndValues F) :
    (T.juxtapose S).HasEndValues {e | e ∘ Fin.castAdd b' ∈ E ∧ e ∘ Fin.natAdd b ∈ F} := by
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings b b'
  have hpull : ∀ {f : (T.juxtapose S).Place → G}, (T.juxtapose S).IsMeridianLabelling f →
      T.IsMeridianLabelling (f ∘ φ ∘ inl) ∧ S.IsMeridianLabelling (f ∘ φ ∘ inr) := fun {f} hf => by
    have h : ∀ y, f (φ (Sum.map T.edge S.edge y)) = (f (φ y))⁻¹ := fun y => by
      have := hf.edge (φ y)
      change f (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y)) = _ at this
      rw [Equiv.permCongr_apply, φ.symm_apply_apply] at this
      exact this
    exact ⟨⟨fun x => h (inl x), fun c => hf.rule (Fin.castAdd _ c)⟩,
      fun x => h (inr x), fun c => hf.rule (Fin.natAdd _ c)⟩
  refine ⟨fun e => ⟨?_, ?_⟩, fun {f f'} hf hf' hff' => ?_⟩
  · rintro ⟨he, he'⟩
    obtain ⟨u, hu, hue⟩ := (hT.mem_iff _).1 he
    obtain ⟨v, hv, hve⟩ := (hS.mem_iff _).1 he'
    have hl : ∀ y, Sum.elim u v (φ.symm (φ (inl y))) = u y := fun y => by
      rw [φ.symm_apply_apply]; rfl
    have hr : ∀ y, Sum.elim u v (φ.symm (φ (inr y))) = v y := fun y => by
      rw [φ.symm_apply_apply]; rfl
    refine ⟨Sum.elim u v ∘ φ.symm, ⟨fun x => ?_, fun c => ?_⟩, funext fun i => ?_⟩
    · obtain ⟨y, rfl⟩ := φ.surjective x
      show Sum.elim u v (φ.symm (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y))) =
        (Sum.elim u v (φ.symm (φ y)))⁻¹
      simp only [Equiv.permCongr_apply, φ.symm_apply_apply]
      rcases y with y | y
      exacts [hu.edge y, hv.edge y]
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact (congrArg MeridianRule (funext fun s => (hl (inl (c, s))).symm)).mp (hu.rule c)
      · exact (congrArg MeridianRule (funext fun s => (hr (inl (c, s))).symm)).mp (hv.rule c)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      exacts [(hl (inr i)).trans (congrFun hue i), (hr (inr i)).trans (congrFun hve i)]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hT.mem (hpull hf).1, hS.mem (hpull hf).2⟩
  · refine φ.surjective.injective_comp_right (funext ?_)
    rintro (x | x)
    · exact congrFun (hT.ext (hpull hf).1 (hpull hf').1
        (funext fun i => congrFun hff' (Fin.castAdd b' i))) x
    · exact congrFun (hS.ext (hpull hf).2 (hpull hf').2
        (funext fun i => congrFun hff' (Fin.natAdd b i))) x

end HasEndValues

section Join

variable {J : UnorientedVirtualTangleDiagram (b + 2)}

private theorem exists_keep {z : J.Place} (h : z ≠ inr ⟨b, by omega⟩)
    (h' : z ≠ inr ⟨b + 1, by omega⟩) :
    ∃ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x = z := by
  rcases z with y | i
  · exact ⟨inl y, rfl⟩
  · refine ⟨inr ⟨i, ?_⟩, rfl⟩
    by_contra hi
    rcases (show (i : ℕ) = b ∨ (i : ℕ) = b + 1 by omega) with e | e
    exacts [h (congrArg inr (Fin.ext e)), h' (congrArg inr (Fin.ext e))]

/-- A labelling with inverse values at the last two ends gives one of the joined code. -/
theorem IsMeridianLabelling.join {f : J.Place → G} (hf : J.IsMeridianLabelling f)
    (hpq : f (inr ⟨b + 1, by omega⟩) = (f (inr ⟨b, by omega⟩))⁻¹) :
    J.joinLastEnds.IsMeridianLabelling (f ∘ keepEnds _) := by
  refine ⟨fun x => ?_, hf.rule⟩
  refine (congrArg f (keepEnds_edge_joinLastEnds x)).trans ?_
  have h := hf.edge (keepEnds _ x)
  show f (J.throughJoin x) = (f (keepEnds _ x))⁻¹
  unfold throughJoin
  simp only
  split_ifs with h₁ h₂
  · rw [h₁] at h
    rw [hf.edge, hpq, inv_inv, h]
  · rw [h₂, hpq] at h
    rw [hf.edge, inv_injective h]
  · exact h

/-- A labelling of the joined code comes from one with inverse values at the last two ends. -/
theorem IsMeridianLabelling.exists_of_join
    {g : (Fin J.numCrossings × Fin 4) ⊕ Fin b → G} (hg : J.joinLastEnds.IsMeridianLabelling g) :
    ∃ f, J.IsMeridianLabelling f ∧
      f (inr ⟨b + 1, by omega⟩) = (f (inr ⟨b, by omega⟩))⁻¹ ∧ f ∘ keepEnds _ = g := by
  classical
  set p : J.Place := inr ⟨b, by omega⟩ with hp'
  set q : J.Place := inr ⟨b + 1, by omega⟩ with hq'
  have hpq : p ≠ q := by simp [hp', hq']
  have hkp : ∀ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x ≠ p := fun x =>
    keepEnds_ne x _ le_rfl
  have hkq : ∀ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x ≠ q := fun x =>
    keepEnds_ne x _ (by simp)
  have hinj : Injective (keepEnds J.numCrossings (b := b)) := fun x y h => by
    have := congrArg (dropEnds x) h
    rwa [dropEnds_keepEnds, dropEnds_keepEnds] at this
  -- the value at the first of the joined ends
  obtain ⟨u, hu, hv⟩ : ∃ u, (∀ x, J.edge (keepEnds _ x) = p → g x = u⁻¹) ∧
      ∀ x, J.edge (keepEnds _ x) = q → g x = u := by
    by_cases h : J.edge p = q
    · refine ⟨1, fun x hx => absurd ?_ (hkq x), fun x hx => absurd ?_ (hkp x)⟩
      · rw [← J.edge_edge (keepEnds _ x), hx, h]
      · exact J.edge.injective (hx.trans h.symm)
    obtain ⟨xp, hxp⟩ := exists_keep (J.edge_ne p) h
    refine ⟨(g xp)⁻¹, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hinj (J.edge.injective (hx.trans (by rw [hxp, J.edge_edge]))), inv_inv]
    · have : J.joinLastEnds.edge x = xp := hinj <| by
        refine (keepEnds_edge_joinLastEnds x).trans ?_
        rw [throughJoin, hxp]
        exact (if_neg fun h' => hpq (h'.symm.trans hx)).trans (if_pos hx)
      have h₁ := hg.edge x
      erw [this] at h₁
      rw [h₁, inv_inv]
  let f : J.Place → G := Function.extend (keepEnds J.numCrossings) g
    fun z => if z = p then u else u⁻¹
  have hk : ∀ x, f (keepEnds _ x) = g x := fun x => hinj.extend_apply g _ x
  have hfp : f p = u := (extend_apply' _ _ _ fun ⟨x, hx⟩ => hkp x hx).trans (if_pos rfl)
  have hfq : f q = u⁻¹ := (extend_apply' _ _ _ fun ⟨x, hx⟩ => hkq x hx).trans (if_neg hpq.symm)
  refine ⟨f, ⟨fun z => ?_, fun c => ?_⟩, hfq.trans (by rw [hfp]), funext hk⟩
  · have hflip : ∀ x, f (J.edge (keepEnds _ x)) = (f (keepEnds _ x))⁻¹ := fun x => by
      by_cases h : J.edge (keepEnds _ x) = p
      · rw [h, hfp, hk, hu x h, inv_inv]
      by_cases h' : J.edge (keepEnds _ x) = q
      · rw [h', hfq, hk, hv x h']
      obtain ⟨y, hy⟩ := exists_keep h h'
      have : J.joinLastEnds.edge x = y := hinj <| by
        refine (keepEnds_edge_joinLastEnds x).trans ?_
        rw [throughJoin]
        exact (if_neg h).trans ((if_neg h').trans hy.symm)
      rw [← hy, hk, hk, ← this]
      exact hg.edge x
    by_cases h : J.edge z = p
    · by_cases h' : z = q
      · rw [h, h', hfp, hfq, inv_inv]
      obtain ⟨y, rfl⟩ := exists_keep (fun h'' => J.edge_ne z (h.trans h''.symm)) h'
      exact hflip y
    by_cases h' : J.edge z = q
    · by_cases h'' : z = p
      · rw [h', h'', hfp, hfq]
      obtain ⟨y, rfl⟩ := exists_keep h'' (fun h3 => J.edge_ne z (h'.trans h3.symm))
      exact hflip y
    obtain ⟨y, hy⟩ := exists_keep h h'
    have h2 := hflip y
    rw [hy, J.edge_edge] at h2
    rw [h2, inv_inv]
  · exact (congrArg MeridianRule (funext fun s => hk (inl (c, s)))).mpr (hg.rule c)

/-- Labellings that agree away from the joined ends agree, unless these close up a circle. -/
theorem IsMeridianLabelling.eq_of_join {f f' : J.Place → G} (hf : J.IsMeridianLabelling f)
    (hf' : J.IsMeridianLabelling f') (h : f ∘ keepEnds _ (b := b) = f' ∘ keepEnds _)
    (hne : J.edge (inr ⟨b, by omega⟩) ≠ inr ⟨b + 1, by omega⟩) : f = f' := by
  funext z
  have key : ∀ z, (∃ x, keepEnds _ x = J.edge z) → f z = f' z := by
    rintro z ⟨x, hx⟩
    rw [← J.edge_edge z, hf.edge, hf'.edge, ← hx]
    exact congrArg (·⁻¹) (congrFun h x)
  by_cases h₁ : z = inr ⟨b, by omega⟩
  · subst h₁
    exact key _ (exists_keep (J.edge_ne _) hne)
  by_cases h₂ : z = inr ⟨b + 1, by omega⟩
  · subst h₂
    exact key _ (exists_keep (fun e => hne (by rw [← e, J.edge_edge])) (J.edge_ne _))
  obtain ⟨x, rfl⟩ := exists_keep h₁ h₂
  exact congrFun h x

namespace HasEndValues

/-- Joining the last two ends, when their values are determined by the others. -/
theorem joinLastEnds {E : Set (Fin (b + 2) → G)} (h : J.HasEndValues E)
    (huniq : ∀ e a a', Fin.snoc (Fin.snoc e a) a⁻¹ ∈ E → Fin.snoc (Fin.snoc e a') a'⁻¹ ∈ E →
      a = a') :
    J.joinLastEnds.HasEndValues {e | ∃ a, Fin.snoc (Fin.snoc e a) a⁻¹ ∈ E} := by
  have hends : ∀ {f : J.Place → G}, f (inr ⟨b + 1, by omega⟩) = (f (inr ⟨b, by omega⟩))⁻¹ →
      f ∘ inr = Fin.snoc (Fin.snoc ((f ∘ keepEnds _) ∘ inr) (f (inr ⟨b, by omega⟩)))
        (f (inr ⟨b, by omega⟩))⁻¹ := fun {f} hpq => by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact hpq
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; rfl
  refine ⟨fun e => ⟨?_, ?_⟩, fun {g g'} hg hg' hgg' => ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf, hfe⟩ := (h.mem_iff _).1 ha
    have hp : f (inr ⟨b, by omega⟩) = a := by
      have := congrFun hfe (Fin.last b).castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_last] at this
      exact this
    have hq : f (inr ⟨b + 1, by omega⟩) = a⁻¹ := by
      have := congrFun hfe (Fin.last (b + 1))
      rw [Fin.snoc_last] at this
      exact this
    refine ⟨_, hf.join (by rw [hq, hp]), funext fun i => ?_⟩
    have := congrFun hfe i.castSucc.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    exact this
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨f, hf, hpq, rfl⟩ := hg.exists_of_join
    exact ⟨f (inr ⟨b, by omega⟩), hends hpq ▸ h.mem hf⟩
  · obtain ⟨f, hf, hpq, rfl⟩ := hg.exists_of_join
    obtain ⟨f', hf', hpq', rfl⟩ := hg'.exists_of_join
    have h₁ := hends hpq ▸ h.mem hf
    have h₂ := hends hpq' ▸ h.mem hf'
    rw [show ((f' ∘ keepEnds _) ∘ inr) = ((f ∘ keepEnds _ (b := b)) ∘ inr) from hgg'.symm] at h₂
    refine congrArg (· ∘ keepEnds _) (h.ext hf hf' ?_)
    rw [hends hpq, hends hpq', huniq _ _ _ h₁ h₂]
    exact congrArg (fun e => Fin.snoc (Fin.snoc e _) _) hgg'

end HasEndValues

end Join

namespace HasEndValues

variable {T S : UnorientedVirtualTangleDiagram 4} {E F : Set (Fin 4 → G)}

/-- The sum of two tangles, when the values at the joins are determined by those at the outer
ends. -/
theorem sum (hT : T.HasEndValues E) (hS : S.HasEndValues F)
    (huniq : ∀ s ∈ F, ∀ s' ∈ F, s 1 = s' 1 → s 2 = s' 2 → s 0 = s' 0 ∧ s 3 = s' 3) :
    (T.sum S).HasEndValues
      {e | ∃ a c, ![e 0, a, c, e 3] ∈ E ∧ ![a⁻¹, e 1, e 2, c⁻¹] ∈ F} := by
  have key : ∀ (e : Fin 4 → G) a c,
      ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc e a) a⁻¹) c) c⁻¹ ∘ sumOrder) ∘ Fin.castAdd 4 ∈ E ∧
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc e a) a⁻¹) c) c⁻¹ ∘ sumOrder) ∘ Fin.natAdd 4 ∈ F) ↔
      ![e 0, a, c, e 3] ∈ E ∧ ![a⁻¹, e 1, e 2, c⁻¹] ∈ F := fun e a c => by
    refine Iff.of_eq (congrArg₂ And (congrArg (· ∈ E) ?_) (congrArg (· ∈ F) ?_)) <;>
      (funext i; fin_cases i <;> rfl)
  have h₁ := (hT.juxtapose hS).renumberEnds sumOrder
  refine ((h₁.joinLastEnds ?_).joinLastEnds ?_).congr fun e => exists_congr fun a =>
    exists_congr fun c => key e a c
  · intro e c c' hc hc'
    exact inv_injective (huniq _ hc.2 _ hc'.2 rfl rfl).2
  · rintro e a a' ⟨c, hc⟩ ⟨c', hc'⟩
    exact inv_injective (huniq _ ((key e a c).1 hc).2 _ ((key e a' c').1 hc').2 rfl rfl).1

end HasEndValues

end Canon.UnorientedVirtualTangleDiagram

end
