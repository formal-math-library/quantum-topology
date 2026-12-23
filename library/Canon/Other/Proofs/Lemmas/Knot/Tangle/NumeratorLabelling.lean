import Canon.Other.Proofs.Lemmas.Knot.Tangle.MeridianLabelling
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup

/-!
# Labellings of sums and closures of three tangles

A labelling of a sum of two tangle codes by meridians is a pair of labellings that are inverse
along the joins. Hence one of the numerator closure of three tangles in a row is a triple of
labellings, each inverse to the next along the joins, cyclically.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.exists_labellings_of_numeratorClosure`
* `Canon.UnorientedVirtualTangleDiagram.exists_numeratorClosure_labelling`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {G : Type*} [Group G] {T S : UnorientedVirtualTangleDiagram 4}

/-- A labelling of a sum restricts to labellings of the two summands. -/
theorem IsMeridianLabelling.exists_of_sum {f : (T.sum S).Place → G}
    (hf : (T.sum S).IsMeridianLabelling f) :
    ∃ u v, T.IsMeridianLabelling u ∧ S.IsMeridianLabelling v ∧
      v (inr 0) = (u (inr 1))⁻¹ ∧ v (inr 3) = (u (inr 2))⁻¹ ∧
      f ∘ inr = ![u (inr 0), v (inr 1), v (inr 2), u (inr 3)] ∧
      (∀ c s, f (inl (Fin.castAdd _ c, s)) = u (inl (c, s))) ∧
      ∀ c s, f (inl (Fin.natAdd _ c, s)) = v (inl (c, s)) := by
  obtain ⟨f₂, hf₂, hp₂, rfl⟩ := hf.exists_of_join
  obtain ⟨f₁, hf₁, hp₁, rfl⟩ := hf₂.exists_of_join
  set σ := Equiv.sumCongr (Equiv.refl (Fin (T.juxtapose S).numCrossings × Fin 4)) sumOrder with hσ
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings 4 4
  have h₀ : (T.juxtapose S).IsMeridianLabelling (f₁ ∘ σ) :=
    isMeridianLabelling_renumberEnds_iff.1 hf₁
  have h : ∀ y, f₁ (σ (φ (Sum.map T.edge S.edge y))) = (f₁ (σ (φ y)))⁻¹ := fun y => by
    have := h₀.edge (φ y)
    change f₁ (σ (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y))) = _ at this
    rw [Equiv.permCongr_apply, φ.symm_apply_apply] at this
    exact this
  exact ⟨fun z => f₁ (σ (φ (inl z))), fun z => f₁ (σ (φ (inr z))),
    ⟨fun x => h (inl x), fun c => h₀.rule (Fin.castAdd _ c)⟩,
    ⟨fun x => h (inr x), fun c => h₀.rule (Fin.natAdd _ c)⟩,
    hp₂.trans rfl, hp₁.trans rfl, funext fun i => by fin_cases i <;> rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Labellings of two tangles that are inverse along the joins make one of their sum. -/
theorem IsMeridianLabelling.exists_sum {u : T.Place → G} {v : S.Place → G}
    (hu : T.IsMeridianLabelling u) (hv : S.IsMeridianLabelling v)
    (h₀ : v (inr 0) = (u (inr 1))⁻¹) (h₃ : v (inr 3) = (u (inr 2))⁻¹) :
    ∃ f, (T.sum S).IsMeridianLabelling f ∧
      f ∘ inr = ![u (inr 0), v (inr 1), v (inr 2), u (inr 3)] ∧
      (∀ c s, f (inl (Fin.castAdd _ c, s)) = u (inl (c, s))) ∧
      ∀ c s, f (inl (Fin.natAdd _ c, s)) = v (inl (c, s)) := by
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings 4 4
  set σ := Equiv.sumCongr (Equiv.refl (Fin (T.juxtapose S).numCrossings × Fin 4)) sumOrder
  let g : (T.juxtapose S).Place → G := Sum.elim u v ∘ φ.symm
  have hl : ∀ y, g (φ (inl y)) = u y := fun y => congrArg (Sum.elim u v) (φ.symm_apply_apply _)
  have hr : ∀ y, g (φ (inr y)) = v y := fun y => congrArg (Sum.elim u v) (φ.symm_apply_apply _)
  have hg : (T.juxtapose S).IsMeridianLabelling g := by
    refine ⟨fun x => ?_, fun c => ?_⟩
    · obtain ⟨y, rfl⟩ := φ.surjective x
      show Sum.elim u v (φ.symm (φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y))) =
        (Sum.elim u v (φ.symm (φ y)))⁻¹
      simp only [Equiv.permCongr_apply, φ.symm_apply_apply]
      rcases y with y | y
      exacts [hu.edge y, hv.edge y]
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact (congrArg MeridianRule (funext fun s => (hl (inl (c, s))).symm)).mp (hu.rule c)
      · exact (congrArg MeridianRule (funext fun s => (hr (inl (c, s))).symm)).mp (hv.rule c)
  have h₁ : ((T.juxtapose S).renumberEnds sumOrder).IsMeridianLabelling (g ∘ σ.symm) := by
    refine isMeridianLabelling_renumberEnds_iff.2 ?_
    convert hg using 1
    funext z
    exact congrArg g (σ.symm_apply_apply z)
  have h₂ := h₁.join (b := 2 + 2 + 2) <| by
    show g (φ (inr (inr 3))) = (g (φ (inl (inr 2))))⁻¹
    rw [hl, hr, h₃]
  have h₄ := h₂.join (b := 2 + 2) <| by
    show g (φ (inr (inr 0))) = (g (φ (inl (inr 1))))⁻¹
    rw [hl, hr, h₀]
  refine ⟨_, h₄, funext fun i => ?_, fun c s => hl (inl (c, s)), fun c s => hr (inl (c, s))⟩
  fin_cases i
  exacts [hl (inr 0), hr (inr 1), hr (inr 2), hl (inr 3)]

/-- A labelling of a numerator closure comes from one of the tangle that is inverse at the ends
that are joined. -/
theorem exists_of_numeratorClosure {f : Fin T.numCrossings × Fin 4 → G}
    (hf : (numeratorClosure T).IsMeridianLabelling f) :
    ∃ g, T.IsMeridianLabelling g ∧ g (inr 1) = (g (inr 0))⁻¹ ∧ g (inr 3) = (g (inr 2))⁻¹ ∧
      ∀ y, g (inl y) = f y := by
  set T₂ := T.joinLastEnds (b := 2)
  have h₀ : T₂.joinLastEnds.IsMeridianLabelling (Sum.elim f fun i : Fin 0 => i.elim0) := by
    refine ⟨?_, hf.rule⟩
    rintro (x | i)
    · have h := hf.edge x
      change f (Equiv.sumEmpty _ _ (T₂.joinLastEnds.edge (inl x))) = _ at h
      rcases hy : T₂.joinLastEnds.edge (inl x) with y | i
      · rw [hy] at h; exact h
      · exact i.elim0
    · exact i.elim0
  obtain ⟨g₂, hg₂, hp₂, hk₂⟩ := h₀.exists_of_join
  obtain ⟨g, hg, hp, rfl⟩ := hg₂.exists_of_join
  exact ⟨g, hg, hp₂, hp, fun y => congrFun hk₂ (inl y)⟩

/-- A labelling of a tangle that is inverse at the ends that are joined gives one of the numerator
closure. -/
theorem IsMeridianLabelling.numeratorClosure {g : T.Place → G} (hg : T.IsMeridianLabelling g)
    (h₁ : g (inr 1) = (g (inr 0))⁻¹) (h₃ : g (inr 3) = (g (inr 2))⁻¹) :
    (UnorientedVirtualTangleDiagram.numeratorClosure T).IsMeridianLabelling fun y => g (inl y) := by
  have j₂ := (hg.join (b := 2) h₃).join (b := 0) h₁
  refine ⟨fun y => ?_, hg.rule⟩
  have h' := j₂.edge (inl y)
  show g (inl (Equiv.sumEmpty _ _ (((T.joinLastEnds (b := 2)).joinLastEnds).edge (inl y)))) = _
  rcases hy : ((T.joinLastEnds (b := 2)).joinLastEnds).edge (inl y) with w | i
  · rw [hy] at h'; exact h'
  · exact i.elim0

variable {R₁ R₂ R₃ : UnorientedVirtualTangleDiagram 4}

/-- Three tangles side by side, closed up at the top and at the bottom. -/
abbrev threeRow (R₁ R₂ R₃ : UnorientedVirtualTangleDiagram 4) : UnorientedDiagram :=
  numeratorClosure (((zeroTangle.sum R₁).sum R₂).sum R₃)

/-- The crossings of the first tangle of a row of three. -/
def rowFirst (c : Fin R₁.numCrossings) : Fin (threeRow R₁ R₂ R₃).numCrossings :=
  Fin.castAdd R₃.numCrossings (Fin.castAdd R₂.numCrossings (Fin.natAdd 0 c))

/-- The crossings of the second tangle of a row of three. -/
def rowSecond (c : Fin R₂.numCrossings) : Fin (threeRow R₁ R₂ R₃).numCrossings :=
  Fin.castAdd R₃.numCrossings (Fin.natAdd (zeroTangle.sum R₁).numCrossings c)

/-- The crossings of the third tangle of a row of three. -/
def rowThird (c : Fin R₃.numCrossings) : Fin (threeRow R₁ R₂ R₃).numCrossings :=
  Fin.natAdd ((zeroTangle.sum R₁).sum R₂).numCrossings c

/-- Every crossing of a row of three lies in one of them. -/
theorem rowCases {P : Fin (threeRow R₁ R₂ R₃).numCrossings → Prop}
    (h₁ : ∀ c, P (rowFirst c)) (h₂ : ∀ c, P (rowSecond c)) (h₃ : ∀ c, P (rowThird c)) :
    ∀ c, P c :=
  Fin.addCases (fun c => Fin.addCases (fun c => Fin.addCases (fun c => c.elim0) h₁ c) h₂ c) h₃

/-- The labellings `f₁`, `f₂`, `f₃` of three tangles in a row are inverse along the joins,
cyclically. -/
structure IsRowLabelling (f₁ : R₁.Place → G) (f₂ : R₂.Place → G) (f₃ : R₃.Place → G) : Prop where
  labels₁ : R₁.IsMeridianLabelling f₁
  labels₂ : R₂.IsMeridianLabelling f₂
  labels₃ : R₃.IsMeridianLabelling f₃
  lower₁ : f₂ (inr 0) = (f₁ (inr 1))⁻¹
  upper₁ : f₂ (inr 3) = (f₁ (inr 2))⁻¹
  lower₂ : f₃ (inr 0) = (f₂ (inr 1))⁻¹
  upper₂ : f₃ (inr 3) = (f₂ (inr 2))⁻¹
  lower₃ : f₁ (inr 0) = (f₃ (inr 1))⁻¹
  upper₃ : f₁ (inr 3) = (f₃ (inr 2))⁻¹

/-- A labelling of the closure of a row of three tangles comes from a cyclic triple. -/
theorem exists_labellings_of_numeratorClosure
    {f : Fin (threeRow R₁ R₂ R₃).numCrossings × Fin 4 → G}
    (hf : (threeRow R₁ R₂ R₃).IsMeridianLabelling f) :
    ∃ f₁ f₂ f₃, IsRowLabelling (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) f₁ f₂ f₃ ∧
      (∀ c s, f (rowFirst c, s) = f₁ (inl (c, s))) ∧
      (∀ c s, f (rowSecond c, s) = f₂ (inl (c, s))) ∧
      ∀ c s, f (rowThird c, s) = f₃ (inl (c, s)) := by
  obtain ⟨g, hg, hp₂, hp, k₂⟩ := exists_of_numeratorClosure hf
  obtain ⟨u, f₃, hu, hf₃, hj₃, hj₃', he₃, hsu, hs₃⟩ := hg.exists_of_sum
  obtain ⟨u', f₂, hu', hf₂, hj₂, hj₂', he₂, hsu', hs₂⟩ := hu.exists_of_sum
  obtain ⟨z, f₁, hz, hf₁, hj₁, hj₁', he₁, -, hs₁⟩ := hu'.exists_of_sum
  have hz₀ : z (inr 1) = (z (inr 0))⁻¹ := hz.edge (inr 0)
  have hz₃ : z (inr 2) = (z (inr 3))⁻¹ := hz.edge (inr 3)
  have e : ∀ i, g (inr i) = ![u (inr 0), f₃ (inr 1), f₃ (inr 2), u (inr 3)] i := congrFun he₃
  have e₂ : ∀ i, u (inr i) = ![u' (inr 0), f₂ (inr 1), f₂ (inr 2), u' (inr 3)] i := congrFun he₂
  have e₁ : ∀ i, u' (inr i) = ![z (inr 0), f₁ (inr 1), f₁ (inr 2), z (inr 3)] i := congrFun he₁
  refine ⟨f₁, f₂, f₃, ⟨hf₁, hf₂, hf₃, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun c s => ?_, fun c s => ?_,
    fun c s => ?_⟩
  · rw [hj₂, e₁]; rfl
  · rw [hj₂', e₁]; rfl
  · rw [hj₃, e₂]; rfl
  · rw [hj₃', e₂]; rfl
  · have h : g (inr 1) = (g (inr 0))⁻¹ := hp₂
    rw [e 1, e 0] at h
    change f₃ (inr 1) = (u (inr 0))⁻¹ at h
    rw [h, inv_inv, e₂ 0]
    show f₁ (inr 0) = u' (inr 0)
    rw [e₁ 0, hj₁, hz₀, inv_inv]
    rfl
  · have h : g (inr 3) = (g (inr 2))⁻¹ := hp
    rw [e 3, e 2] at h
    change u (inr 3) = (f₃ (inr 2))⁻¹ at h
    rw [← h, e₂ 3]
    show f₁ (inr 3) = u' (inr 3)
    rw [e₁ 3, hj₁', hz₃, inv_inv]
    rfl
  · exact (k₂ _).symm.trans ((hsu _ s).trans ((hsu' _ s).trans (hs₁ c s)))
  · exact (k₂ _).symm.trans ((hsu _ s).trans (hs₂ c s))
  · exact (k₂ _).symm.trans (hs₃ c s)

/-- A cyclic triple makes a labelling of the closure of a row of three tangles. -/
theorem exists_numeratorClosure_labelling {f₁ : R₁.Place → G} {f₂ : R₂.Place → G}
    {f₃ : R₃.Place → G} (h : IsRowLabelling f₁ f₂ f₃) :
    ∃ f, (threeRow R₁ R₂ R₃).IsMeridianLabelling f ∧
      (∀ c s, f (rowFirst c, s) = f₁ (inl (c, s))) ∧
      (∀ c s, f (rowSecond c, s) = f₂ (inl (c, s))) ∧
      ∀ c s, f (rowThird c, s) = f₃ (inl (c, s)) := by
  let z : zeroTangle.Place → G :=
    Sum.elim (fun x => x.1.elim0) ![f₁ (inr 0), (f₁ (inr 0))⁻¹, (f₁ (inr 3))⁻¹, f₁ (inr 3)]
  have hz : zeroTangle.IsMeridianLabelling z := by
    refine ⟨?_, fun c => c.elim0⟩
    rintro (⟨c, -⟩ | i)
    · exact c.elim0
    · fin_cases i
      exacts [rfl, (inv_inv _).symm, (inv_inv _).symm, rfl]
  obtain ⟨u', hu', he₁, -, hs₁⟩ :=
    hz.exists_sum h.labels₁ (inv_inv _).symm (inv_inv _).symm
  have e₁ : ∀ i, u' (inr i) = ![z (inr 0), f₁ (inr 1), f₁ (inr 2), z (inr 3)] i := congrFun he₁
  obtain ⟨u, hu, he₂, hsu', hs₂⟩ := hu'.exists_sum h.labels₂
    (by rw [e₁]; exact h.lower₁) (by rw [e₁]; exact h.upper₁)
  have e₂ : ∀ i, u (inr i) = ![u' (inr 0), f₂ (inr 1), f₂ (inr 2), u' (inr 3)] i := congrFun he₂
  obtain ⟨g, hg, he₃, hsu, hs₃⟩ := hu.exists_sum h.labels₃
    (by rw [e₂]; exact h.lower₂) (by rw [e₂]; exact h.upper₂)
  have e : ∀ i, g (inr i) = ![u (inr 0), f₃ (inr 1), f₃ (inr 2), u (inr 3)] i := congrFun he₃
  have hj₃ : g (inr 3) = (g (inr 2))⁻¹ := by
    rw [e 3, e 2]
    show u (inr 3) = (f₃ (inr 2))⁻¹
    rw [e₂ 3]
    show u' (inr 3) = _
    rw [e₁ 3]
    exact h.upper₃
  have hj₁ : g (inr 1) = (g (inr 0))⁻¹ := by
    rw [e 1, e 0]
    show f₃ (inr 1) = (u (inr 0))⁻¹
    rw [e₂ 0]
    show _ = (u' (inr 0))⁻¹
    rw [e₁ 0]
    show _ = (f₁ (inr 0))⁻¹
    rw [h.lower₃, inv_inv]
  exact ⟨fun y => g (inl y), hg.numeratorClosure hj₁ hj₃,
    fun c s => (hsu _ s).trans ((hsu' _ s).trans (hs₁ c s)),
    fun c s => (hsu _ s).trans (hs₂ c s), fun c s => hs₃ c s⟩

end Canon.UnorientedVirtualTangleDiagram

end
