/-
The class of the multicurve induced under a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Turning
import Canon.Lemmas.ThreeDIndex.SideFlux

/-!
# The class of an induced multicurve

Weights of corners have the same flux exactly when they differ by a constant in every truncation
triangle.  If two multicurves of `T` differ in this way by the weights `u` of the vertices, those
induced under a 2–3 move differ by the weights that are `u` at the old vertices and, at the new
vertex in the cusp of a pole, that at which the constant of the old triangle there is the same.

## Main results

* `TuraevViro.GluedTetrahedra.TwoThreeMove.IsInduced.homologyClass_eq`: multicurves of one class
  induce multicurves of one class.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}

/-- Two weightings of the corners have the same flux through every side exactly when, in every
triangle, their differences at any two corners agree. -/
theorem sideFlux_eq_sideFlux_iff {w w' : T.Tet → Fin 4 → Fin 4 → ℤ} :
    T.sideFlux w = T.sideFlux w' ↔ ∀ t a c d, a ≠ c → a ≠ d →
      w t a c - w t a d = w' t a c - w' t a d := by
  refine ⟨fun h t a c d hac had => ?_, fun h => funext fun t => funext fun a => funext fun b => ?_⟩
  · rcases eq_or_ne c d with rfl | hcd
    · simp
    have hσ : ∀ a c d : Fin 4, a ≠ c → a ≠ d → c ≠ d →
        ∃ σ : Perm (Fin 4), σ 0 = a ∧ σ 2 = c ∧ σ 3 = d := by
      decide +kernel
    obtain ⟨σ, rfl, rfl, rfl⟩ := hσ a c d hac had hcd
    have := congrFun (congrFun (congrFun h t) (σ 0)) (σ 1)
    rw [sideFlux_eq_sign, sideFlux_eq_sign] at this
    exact mul_left_cancel₀ (Perm.sign σ).ne_zero this
  · refine sum_congr rfl fun π hπ => ?_
    obtain ⟨-, rfl, -⟩ := (mem_filter.1 hπ).2
    exact h t _ _ _ (π.injective.ne (by decide)) (π.injective.ne (by decide))

/-- The flux is additive. -/
theorem sideFlux_neg_add (w w' : T.Tet → Fin 4 → Fin 4 → ℤ) :
    -T.sideFlux w + T.sideFlux w' = T.sideFlux (-w + w') := by
  ext t a b
  simp only [sideFlux, Pi.add_apply, Pi.neg_apply, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun π _ => by ring

namespace TwoThreeMove

variable (m : TwoThreeMove T T')

/-- The name of an old tetrahedron that contains the edge with the names `v`, `w`. -/
def edgeTet (v w : Fin 5) : Fin 2 :=
  open Classical in if IsPole v then poleTet v else if IsPole w then poleTet w else 0

open Classical in
/-- The weights at the corners of the bipyramid, by names: those of the old vertices, and `-ε v` at
the new vertex in the cusp of a pole `v`. -/
def nameWeight (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) (v w : Fin 5) : ℤ :=
  if IsPole v ∧ IsPole w then -ε v
  else T.vertexWeight u (m.oldTet (edgeTet v w)) (m.oldVertex (edgeTet v w) v)
    (m.oldVertex (edgeTet v w) w)

/-- The weights by names are those of the old vertices. -/
theorem nameWeight_oldLabel (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) (j : Fin 2) {a c : Fin 4}
    (h : a ≠ c) :
    m.nameWeight u ε (m.oldLabel j a) (m.oldLabel j c) = T.vertexWeight u (m.oldTet j) a c := by
  have pole_unique : ∀ (j : Fin 2) (v w : Fin 5), IsPole v → IsPole w → v ≠ missedOld j →
      w ≠ missedOld j → v = w := by
    unfold IsPole
    decide
  have hne := (m.oldLabel_injective j).ne h
  rw [nameWeight, if_neg fun hp =>
    hne (pole_unique j _ _ hp.1 hp.2 (m.oldLabel_ne j a) (m.oldLabel_ne j c))]
  by_cases hpole : IsPole (m.oldLabel j a) ∨ IsPole (m.oldLabel j c)
  · have hj : edgeTet (m.oldLabel j a) (m.oldLabel j c) = j := by
      unfold edgeTet
      split_ifs with h1 h2
      · exact poleTet_eq _ j h1 (m.oldLabel_ne j a)
      · exact poleTet_eq _ j h2 (m.oldLabel_ne j c)
      · exact absurd hpole (not_or.2 ⟨h1, h2⟩)
    rw [hj, m.oldVertex_oldLabel, m.oldVertex_oldLabel]
  rw [not_or] at hpole
  rw [edgeTet, if_neg hpole.1, if_neg hpole.2]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [m.oldVertex_oldLabel, m.oldVertex_oldLabel]
  -- both corners are at one vertex on the inner triangle
  change T.vertexWeight u (m.oldTet 0) (m.oldVertex 0 (m.oldLabel 1 a))
    (m.oldVertex 0 (m.oldLabel 1 c)) = T.vertexWeight u (m.oldTet 1) a c
  set a₀ := m.oldVertex 0 (m.oldLabel 1 a) with ha₀
  set c₀ := m.oldVertex 0 (m.oldLabel 1 c) with hc₀
  have la : m.oldLabel 0 a₀ = m.oldLabel 1 a :=
    m.oldLabel_oldVertex fun e => hpole.1 (e ▸ isPole_missedOld 0)
  have lc : m.oldLabel 0 c₀ = m.oldLabel 1 c :=
    m.oldLabel_oldVertex fun e => hpole.2 (e ▸ isPole_missedOld 0)
  have h0 : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
  obtain ⟨hn, hg⟩ := m.neighbourSide_inner h0
  have hab : a₀ ≠ m.oldVertex 0 0 := fun e => hpole.1 (Or.inl (by rw [← la, e, h0]))
  have hcb : c₀ ≠ m.oldVertex 0 0 := fun e => hpole.2 (Or.inl (by rw [← lc, e, h0]))
  have hac : a₀ ≠ c₀ := fun e => h (m.oldLabel_injective 1 (by rw [← la, e, lc]))
  rw [vertexWeight_of_ne u _ hac, vertexWeight_of_ne u _ h,
    T.vertexAt_gluingPerm _ _ _ _ hab hcb hac]
  refine congrArg u (congrArg T.vertexAt (Subtype.ext ?_))
  simp only [hn]
  rw [m.oldLabel_injective 1 ((hg _ hab).trans la), m.oldLabel_injective 1 ((hg _ hcb).trans lc)]

open Classical in
/-- The weights at the corners of `T'`, given those at the vertices of `T`. -/
def cornerWeight (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) : T'.Tet → Fin 4 → Fin 4 → ℤ :=
  Function.extend m.newTet (fun k a c => m.nameWeight u ε (m.newLabel k a) (m.newLabel k c))
    fun t => if h : t ∉ Set.range m.newTet then T.vertexWeight u (m.keep.symm ⟨t, h⟩).1
      else fun _ _ => 0

/-- In a new tetrahedron the weights are those of the names. -/
theorem cornerWeight_newTet (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) (k : Fin 3) (a c : Fin 4) :
    m.cornerWeight u ε (m.newTet k) a c = m.nameWeight u ε (m.newLabel k a) (m.newLabel k c) := by
  rw [cornerWeight, m.newTet_injective.extend_apply]

/-- In a kept tetrahedron the weights are the old ones. -/
theorem cornerWeight_keep (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ)
    (t : {t : T.Tet // t ∉ Set.range m.oldTet}) :
    m.cornerWeight u ε (m.keep t).1 = T.vertexWeight u t.1 := by
  rw [cornerWeight, Function.extend_apply' _ _ _ (m.keep t).2, dif_pos (m.keep t).2]
  simp

/-- At corresponding sides the weights are those of the old vertices. -/
theorem cornerWeight_sideCorr (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) {x : T.Tet × Fin 4}
    {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)} (h : m.SideCorr x x' φ) {a c : Fin 4}
    (ha : a ≠ x.2) (hc : c ≠ x.2) (hac : a ≠ c) :
    m.cornerWeight u ε x'.1 (φ a) (φ c) = T.vertexWeight u x.1 a c := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := h.cases
  · rw [cornerWeight_keep]; rfl
  · rw [cornerWeight_newTet, m.newLabel_outerMap_of_ne hl ha, m.newLabel_outerMap_of_ne hl hc, hj,
      nameWeight_oldLabel _ _ _ _ hac]

/-- The weights at the corners of `T'` are those of a function of its vertices. -/
theorem exists_vertexWeight_eq_cornerWeight (u : T.CuspVertex → ℤ) (ε : Fin 5 → ℤ) :
    ∃ u' : T'.CuspVertex → ℤ, ∀ t a c, a ≠ c →
      T'.vertexWeight u' t a c = m.cornerWeight u ε t a c := by
  suffices hf : ∀ t b a c, a ≠ c → a ≠ b → c ≠ b → m.cornerWeight u ε t a c =
      m.cornerWeight u ε (T'.neighbourSide t b).1 (T'.gluingPerm t b a) (T'.gluingPerm t b c) by
    obtain ⟨u', hu'⟩ := exists_lift_cuspVertex
      (fun x : T'.Corner => m.cornerWeight u ε x.1.1 x.1.2.1 x.1.2.2) hf
    exact ⟨u', fun t a c h => (vertexWeight_of_ne u' t h).trans (hu' _)⟩
  intro t b a c hac hab hcb
  obtain ⟨k, l, hkl, hk, hl⟩ | ⟨x, φ, hx⟩ := m.inner_or_sideCorr (t, b)
  · simp only at hk hl
    subst hk
    obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
    simp only [hn, cornerWeight_newTet, hg _ hab, hg _ hcb]
  · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
    obtain ⟨hn, hp⟩ := m.glue_outer x (t, b) φ hx y' ψ hy
    simp only at hn hp
    simp only [hn, hp, Perm.mul_apply]
    obtain ⟨a₀, rfl⟩ := φ.surjective a
    obtain ⟨c₀, rfl⟩ := φ.surjective c
    have hφ := hx.apply
    simp only at hφ
    have ha : a₀ ≠ x.2 := fun e => hab (by rw [e, hφ])
    have hc : c₀ ≠ x.2 := fun e => hcb (by rw [e, hφ])
    have hne : a₀ ≠ c₀ := fun e => hac (by rw [e])
    simp only [Perm.inv_def, Equiv.symm_apply_apply]
    have hg : ∀ i, i ≠ x.2 → T.gluingPerm x.1 x.2 i ≠ (T.neighbourSide x.1 x.2).2 :=
      fun i hi => T.gluingPerm_apply_self x.1 x.2 ▸ (T.gluingPerm x.1 x.2).injective.ne hi
    rw [show m.cornerWeight u ε t (φ a₀) (φ c₀) = _ from m.cornerWeight_sideCorr u ε hx ha hc hne,
      show m.cornerWeight u ε y'.1 _ _ = _ from
        m.cornerWeight_sideCorr u ε hy (hg _ ha) (hg _ hc) ((T.gluingPerm _ _).injective.ne hne),
      vertexWeight_of_ne u _ hne, vertexWeight_of_ne u _ ((T.gluingPerm _ _).injective.ne hne),
      T.vertexAt_gluingPerm x.1 x.2 a₀ c₀ ha hc hne]

variable {m} in
/-- **Multicurves of one class induce multicurves of one class:** if two multicurves are
homologous, so are the multicurves that they induce under the move. -/
theorem IsInduced.homologyClass_eq {γ₁ γ₂ : T.NormalMulticurve} {γ₁' γ₂' : T'.NormalMulticurve}
    (h₁ : m.IsInduced γ₁ γ₁') (h₂ : m.IsInduced γ₂ γ₂')
    (hx : γ₁.homologyClass = γ₂.homologyClass) : γ₁'.homologyClass = γ₂'.homologyClass := by
  have hs := γ₁'.sign_perm
  rw [h₁.eq (m.isInduced_induced γ₁ hs), h₂.eq (m.isInduced_induced γ₂ hs)]
  simp only [NormalMulticurve.homologyClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_add, AddSubgroup.coe_neg] at hx ⊢
  obtain ⟨u, hu⟩ := hx
  -- what is left after the weights of the vertices is constant in every triangle
  rw [sideFlux_neg_add] at hu ⊢
  set δ : T.Tet → Fin 4 → Fin 4 → ℤ := -γ₁.cornerTurning + γ₂.cornerTurning
  have hE : ∀ t a c d, a ≠ c → a ≠ d →
      δ t a c - T.vertexWeight u t a c = δ t a d - T.vertexWeight u t a d := fun t a c d hc hd => by
    linarith [sideFlux_eq_sideFlux_iff.1 hu t a c d hc hd]
  -- the constant of the old triangle at a pole
  let ε : Fin 5 → ℤ := fun v =>
    δ (m.oldTet (poleTet v)) (m.oldVertex (poleTet v) v) (m.oldVertex (poleTet v) 1) -
      T.vertexWeight u (m.oldTet (poleTet v)) (m.oldVertex (poleTet v) v)
        (m.oldVertex (poleTet v) 1)
  obtain ⟨u', hu'⟩ := m.exists_vertexWeight_eq_cornerWeight u ε
  refine ⟨u', sideFlux_eq_sideFlux_iff.2 fun t a c d hac had => ?_⟩
  rw [hu' t a c hac, hu' t a d had]
  by_cases ht : t ∉ Set.range m.newTet
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    have hk : ∀ γ : T.NormalMulticurve, ∀ (h : ∀ f, Perm.sign (T'.perm f) = -1),
        (m.induced γ h).cornerTurning (m.keep s).1 = γ.cornerTurning s.1 := fun γ h => by
      funext a c
      simp only [NormalMulticurve.cornerTurning, induced, inducedArcs_keep]
    simp only [cornerWeight_keep, Pi.add_apply, Pi.neg_apply, hk]
    have := hE s.1 a c d hac had
    simp only [δ, Pi.add_apply, Pi.neg_apply] at this
    linarith
  obtain ⟨k, rfl⟩ := not_not.1 ht
  -- by names
  let D : Fin 5 → Fin 5 → ℤ := fun v w =>
    -signedCount (m.newArcs γ₁ k v w) + signedCount (m.newArcs γ₂ k v w)
  have hD : ∀ (h₁ h₂ : ∀ f, Perm.sign (T'.perm f) = -1) {i : Fin 4}, a ≠ i →
      (-(m.induced γ₁ h₁).cornerTurning + (m.induced γ₂ h₂).cornerTurning) (m.newTet k) a i =
        D (m.newLabel k a) (m.newLabel k i) := fun h₁ h₂ i hi => by
    simp only [Pi.add_apply, Pi.neg_apply, NormalMulticurve.cornerTurning, induced,
      m.inducedArcs_newTet _ k hi, D]
  rw [hD _ _ hac, hD _ _ had, cornerWeight_newTet, cornerWeight_newTet]
  set v := m.newLabel k a
  have hv : v ≠ missedNew k := m.newLabel_ne k a
  -- the old triangle in the tetrahedron `j`
  have hold : ∀ (j : Fin 2) {x y : Fin 5}, v ≠ missedOld j → x ≠ missedOld j → y ≠ missedOld j →
      v ≠ x → v ≠ y →
      (-signedCount (m.oldArcs γ₁ j v x) + signedCount (m.oldArcs γ₂ j v x)) -
          m.nameWeight u ε v x =
        (-signedCount (m.oldArcs γ₁ j v y) + signedCount (m.oldArcs γ₂ j v y)) -
          m.nameWeight u ε v y := by
    intro j x y hvj hxj hyj hvx hvy
    have ne {w : Fin 5} (hw : w ≠ missedOld j) (hvw : v ≠ w) :
        m.oldVertex j v ≠ m.oldVertex j w := fun e => hvw (m.oldVertex_injOn j hvj hw e)
    have key {w : Fin 5} (hw : w ≠ missedOld j) (hvw : v ≠ w) :
        m.nameWeight u ε v w =
          T.vertexWeight u (m.oldTet j) (m.oldVertex j v) (m.oldVertex j w) := by
      rw [← nameWeight_oldLabel m u ε j (ne hw hvw), m.oldLabel_oldVertex hvj,
        m.oldLabel_oldVertex hw]
    rw [key hxj hvx, key hyj hvy]
    exact hE _ _ _ _ (ne hxj hvx) (ne hyj hvy)
  suffices h : ∃ e, ∀ w, w ≠ missedNew k → v ≠ w → D v w - m.nameWeight u ε v w = e by
    obtain ⟨e, he⟩ := h
    linarith [he _ (m.newLabel_ne k c) ((m.newLabel_injective k).ne hac),
      he _ (m.newLabel_ne k d) ((m.newLabel_injective k).ne had)]
  have eq_ne : ∀ {w : Fin 5}, ¬IsPole w → ∀ j, w ≠ missedOld j :=
    fun hw j e => hw (e ▸ isPole_missedOld j)
  have pole_ne : ∀ {w : Fin 5}, IsPole w → w ≠ missedOld (poleTet w) := by
    unfold IsPole
    decide
  simp only [D, m.signedCount_newArcs _ k hv, newCount]
  by_cases hv0 : IsPole v
  · refine ⟨ε v, fun w _ hvw => ?_⟩
    simp only [if_pos hv0]
    by_cases hw : IsPole w
    · simp [nameWeight, hv0, hw]
    · rw [if_neg hw, if_neg hw]
      have h1 : ¬IsPole (1 : Fin 5) := by unfold IsPole; decide
      have hv1 : v ≠ 1 := fun e => h1 (e ▸ hv0)
      have e := m.nameWeight_oldLabel u ε (poleTet v)
        ((m.oldVertex_injOn (poleTet v)).ne (pole_ne hv0) (eq_ne h1 _) hv1)
      rw [m.oldLabel_oldVertex (pole_ne hv0), m.oldLabel_oldVertex (eq_ne h1 _)] at e
      refine (hold _ (pole_ne hv0) (eq_ne hw _) (eq_ne h1 _) hvw hv1).trans ?_
      rw [e]
      rfl
  obtain ⟨hz, -, hzv, huniq⟩ := thirdEquator_spec (missedNew k) v (missedNew_not_isPole k) hv0 hv
  set z := thirdEquator (missedNew k) v
  refine ⟨-signedCount ((m.oldArcs γ₁ 0 v z).take (m.commonLength γ₁ v z)) +
    signedCount ((m.oldArcs γ₂ 0 v z).take (m.commonLength γ₂ v z)) - m.nameWeight u ε v z,
      fun w hw hvw => ?_⟩
  simp only [if_neg hv0]
  by_cases hwp : IsPole w
  · simp only [if_pos hwp]
    linarith [hold (poleTet w) (eq_ne hv0 _) (pole_ne hwp) (eq_ne hz _) hvw hzv.symm]
  · simp only [if_neg hwp, huniq w hwp hw hvw.symm]

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
