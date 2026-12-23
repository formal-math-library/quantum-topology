/-
The fundamental groups of listed double covers.
-/
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation

/-!
# The sheets of listed double covers along paths

A listed cocycle gives each path of the space of the list a value mod 2, through the edge group of
its used labels.  Along a path of the cover the sheet, read over the label of the point below,
changes by this value.  So the loops of the space that lift to loops of the cover are those of
value zero: the covering is injective on fundamental groups with the kernel of the homomorphism as
image.

## Main definitions and results

* `NormalSurfaces.Haken.sheetTransport`, `sheetHom`.
* `NormalSurfaces.Haken.exists_cover_sheetHom`.
-/

open Set Topology Filter Canon Manifold3 unitInterval
open NormalSurfaces.EdgeGroup

noncomputable section

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

open scoped Classical in
/-- The values of a listed cocycle on the edge group of the used labels. -/
def sheetValue (hs : isCocycleList d s = true) :
    Presentation (usedComplex d) →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun p => if ∃ t ∈ (usedComplex d).faces, p.1 ∈ t ∧ p.2 ∈ t then
      Multiplicative.ofAdd (bitFun (d.1 + 1) s (labelAt p.1) (labelAt p.2)) else 1) (by
    rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, t, ht, hi, hj, hk⟩)
    · rw [FreeGroup.lift_apply_of]
      exact if_neg hno
    · obtain ⟨-, l, hl, htl⟩ := id ht
      have hm : ∀ u ∈ t, (labelAt u : ℕ) ∈ l := fun u hu => (Finset.mem_filter.1 (htl hu)).2
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [if_pos ⟨t, ht, hi, hj⟩, if_pos ⟨t, ht, hj, hk⟩, if_pos ⟨t, ht, hi, hk⟩, mul_inv_eq_one,
        ← ofAdd_add, bitFun_add_of_mem hs hl (hm i hi) (hm j hj) (hm k hk)])

/-- The value of two labels of a face is the bit of the pair. -/
theorem sheetValue_of (hs : isCocycleList d s = true) {i j : Fin (usedLabels d).length}
    (h : ∃ t ∈ (usedComplex d).faces, i ∈ t ∧ j ∈ t) :
    sheetValue hs (PresentedGroup.of (i, j)) =
      Multiplicative.ofAdd (bitFun (d.1 + 1) s (labelAt i) (labelAt j)) :=
  (PresentedGroup.toGroup.of _).trans (if_pos h)

variable (d) in
/-- The weights of a point at the used labels. -/
def readPoint : C(tetrahedraSpace d, (usedComplex d).stdRealization) :=
  ⟨(listTriangulation d).homeo.symm, (listTriangulation d).homeo.symm.continuous⟩

/-- A chosen label of positive weight. -/
def topLabel (x : tetrahedraSpace d) : Fin (d.1 + 1) :=
  labelAt (starVertex (usedComplex d) (readPoint d x))

/-- The chosen label has positive weight. -/
theorem topLabel_pos (x : tetrahedraSpace d) : 0 < (x : Fin (d.1 + 1) → ℝ) (topLabel x) :=
  mem_openStar_starVertex (usedComplex d) (readPoint d x)

/-- The labels of positive weight of a point lie in one member. -/
theorem exists_member (x : tetrahedraSpace d) :
    ∃ l ∈ d.2, ∀ v, (x : Fin (d.1 + 1) → ℝ) v ≠ 0 → (v : ℕ) ∈ l := by
  obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 x.2
  exact ⟨l, hl, fun v hv => by_contra fun h => hv (hx.2 v fun hm => h (Finset.mem_filter.1 hm).2)⟩

/-- The value of two chosen labels of one member is the bit of the pair. -/
theorem sheetValue_edgeCocycle (hs : isCocycleList d s = true) {x y : tetrahedraSpace d}
    {l : List ℕ} (hl : l ∈ d.2) (hx : (topLabel x : ℕ) ∈ l) (hy : (topLabel y : ℕ) ∈ l) :
    sheetValue hs (edgeCocycle (usedComplex d) (readPoint d x) (readPoint d y)) =
      Multiplicative.ofAdd (bitFun (d.1 + 1) s (topLabel x) (topLabel y)) := by
  have hmem : ∀ {z : tetrahedraSpace d}, (topLabel z : ℕ) ∈ l →
      starVertex (usedComplex d) (readPoint d z) ∈ memberNumbers l := fun h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  exact sheetValue_of hs ⟨memberNumbers l, ⟨⟨_, hmem hx⟩, l, hl, subset_rfl⟩, hmem hx, hmem hy⟩

/-- The values of a listed cocycle along paths. -/
def sheetTransport (hs : isCocycleList d s = true) :
    PathTransport (tetrahedraSpace d) (Multiplicative (ZMod 2)) where
  toFun γ := sheetValue hs ((edgeTransport (usedComplex d)).toFun (γ.map (readPoint d).continuous))
  map_trans γ γ' := by rw [Path.map_trans, (edgeTransport _).map_trans, map_mul]
  map_homotopic h :=
    congrArg (sheetValue hs) ((edgeTransport _).map_homotopic (h.map (readPoint d)))

/-- **The value along a path** is the change of any function that follows the bits of the chosen
labels. -/
theorem mul_sheetTransport (hs : isCocycleList d s = true) {x y : tetrahedraSpace d}
    (γ : Path x y) (h : I → ZMod 2)
    (hh : ∀ t, ∀ᶠ u in 𝓝 t, h u = h t + bitFun (d.1 + 1) s (topLabel (γ t)) (topLabel (γ u))) :
    Multiplicative.ofAdd (h 0) * (sheetTransport hs).toFun γ = Multiplicative.ofAdd (h 1) := by
  set K := usedComplex d
  have hφ := EdgeGroup.isLocalCocycle K
  set γ' := γ.map (readPoint d).continuous
  let Γ := hφ.isCoveringMap.liftPath γ'.toContinuousMap ⟨readPoint d x, 1⟩ γ'.source
  have hpt : ∀ t, (Γ t).point = γ' t := fun t =>
    congrFun (hφ.isCoveringMap.liftPath_lifts γ'.toContinuousMap _ γ'.source) t
  have h0 : Γ 0 = ⟨readPoint d x, 1⟩ := hφ.isCoveringMap.liftPath_zero _ _ _
  let F : I → ZMod 2 := fun t => Multiplicative.toAdd (sheetValue hs (Γ t).value) - h t
  have hF : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).2 fun t => ?_
    obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (hφ.trans (γ' t))
    let O : Set (IsLocalCocycle.Total (edgeCocycle K)) :=
      {e | e.point ∈ U ∧ e.value = (Γ t).value * edgeCocycle K (γ' t) e.point}
    have hO : IsOpen O := by
      rintro ⟨z, g⟩ ⟨hz : z ∈ U, hg : g = (Γ t).value * edgeCocycle K (γ' t) z⟩
      subst hg
      filter_upwards [hUo.mem_nhds hz, hU z hz] with w hw hw'
      exact ⟨hw, by simp only [hw', mul_assoc]⟩
    have ht : Γ t ∈ O := ⟨(hpt t).symm ▸ htU, by rw [hpt, hφ.self, mul_one]⟩
    have hstar : ∀ᶠ u in 𝓝 t, 0 < (γ u : Fin (d.1 + 1) → ℝ) (topLabel (γ t)) :=
      (((continuous_apply (topLabel (γ t))).comp
        (continuous_subtype_val.comp γ.continuous)).continuousAt.eventually
          (lt_mem_nhds (topLabel_pos (γ t))) :)
    filter_upwards [Γ.continuous.continuousAt.eventually (hO.mem_nhds ht), hh t, hstar]
      with u hu hhu hpos
    obtain ⟨l, hl, hlm⟩ := exists_member (γ u)
    have hv : sheetValue hs (edgeCocycle K (γ' t) (γ' u)) =
        Multiplicative.ofAdd (bitFun (d.1 + 1) s (topLabel (γ t)) (topLabel (γ u))) :=
      sheetValue_edgeCocycle hs hl (hlm _ hpos.ne') (hlm _ (topLabel_pos _).ne')
    simp only [F, hu.2, hpt, hhu, map_mul, hv, toAdd_mul, toAdd_ofAdd]
    abel
  have h01 := hF.apply_eq_of_preconnectedSpace 0 1
  simp only [F, h0, map_one, toAdd_one, zero_sub] at h01
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
  show h 0 + Multiplicative.toAdd (sheetValue hs (Γ 1).value) = h 1
  linear_combination (-1 : ZMod 2) * h01

/-- The homomorphism of the fundamental group given by a listed cocycle. -/
def sheetHom (hs : isCocycleList d s = true) (x : tetrahedraSpace d) :
    FundamentalGroup (tetrahedraSpace d) x →* Multiplicative (ZMod 2) where
  toFun g := Quotient.liftOn g (fun γ => (sheetTransport hs).toFun γ)
    fun _ _ h => (sheetTransport hs).map_homotopic h
  map_one' := (sheetTransport hs).map_refl x
  map_mul' g g' := by
    induction g using Path.Homotopic.Quotient.ind
    induction g' using Path.Homotopic.Quotient.ind
    exact ((sheetTransport hs).map_trans _ _).trans (mul_comm _ _)

/-- The homomorphism on the class of a loop is the value along it. -/
theorem sheetHom_mk (hs : isCocycleList d s = true) {x : tetrahedraSpace d} (γ : Path x x) :
    sheetHom hs x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (sheetTransport hs).toFun γ :=
  rfl

variable {p : tetrahedraSpace (coverList d s) → tetrahedraSpace d}

variable (p) in
open scoped Classical in
/-- The sheet of a point of the cover over the chosen label below. -/
def sheetOf (y : tetrahedraSpace (coverList d s)) : ZMod 2 :=
  if 0 < (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s (topLabel (p y)) 0) then 0 else 1

section Sheets

variable (hd : IsTetrahedronList d) (hs : isCocycleList d s = true)
  (hp : ∀ y v, (p y : Fin (d.1 + 1) → ℝ) v =
    (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s v 0) +
      (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s v 1))

include hd hs hp

/-- **A point of the cover is given by the point below and its sheet.** -/
theorem apply_coverLabel (y : tetrahedraSpace (coverList d s)) (v : Fin (d.1 + 1)) (q : ZMod 2) :
    (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s v q) =
      if q = sheetOf p y + bitFun (d.1 + 1) s (topLabel (p y)) v
        then (p y : Fin (d.1 + 1) → ℝ) v else 0 := by
  obtain ⟨l', hl', hy⟩ := exists_member y
  obtain ⟨l, hl, i, -, rfl⟩ := mem_coverList.1 hl'
  have hle : ∀ u ∈ l, u ≤ d.1 := fun u hu => ((hd l hl).2.2 u hu).2
  have hh : l.headI ∈ l := by
    obtain ⟨a, m, rfl⟩ := List.exists_cons_of_length_pos
      (show 0 < l.length by rw [(hd l hl).1]; norm_num)
    exact List.mem_cons_self
  set w : Fin (d.1 + 1) := ⟨l.headI, Nat.lt_succ_of_le (hle _ hh)⟩
  have hlab : ∀ u r, (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s u r) ≠ 0 →
      (u : ℕ) ∈ l ∧ r = i + bitFun (d.1 + 1) s w u := by
    intro u r h
    have hm : coverLabel d s u r ∈ Finset.univ.filter fun k : Fin ((coverList d s).1 + 1) =>
        (k : ℕ) ∈ liftMember d s i l := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy _ h⟩
    rw [filter_mem_liftMember hle (hle _ hh)] at hm
    obtain ⟨u', hu', e⟩ := Finset.mem_image.1 hm
    obtain ⟨rfl, rfl⟩ := coverLabel_injective e
    exact ⟨(Finset.mem_filter.1 hu').2, rfl⟩
  have hsum : ∀ u, (y : Fin ((coverList d s).1 + 1) → ℝ)
      (coverLabel d s u (i + bitFun (d.1 + 1) s w u)) = (p y : Fin (d.1 + 1) → ℝ) u := fun u => by
    rw [hp]
    have hz : ∀ r, r ≠ i + bitFun (d.1 + 1) s w u →
        (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s u r) = 0 := fun r hr =>
      by_contra fun h => hr (hlab u r h).2
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (i + bitFun (d.1 + 1) s w u) with e | e <;>
      rw [e] at hz ⊢
    · rw [hz 1 one_ne_zero, add_zero]
    · rw [hz 0 zero_ne_one, zero_add]
  set a := topLabel (p y)
  have ha := topLabel_pos (p y)
  have hal : (a : ℕ) ∈ l := (hlab a _ ((hsum a).trans_ne ha.ne')).1
  have hsheet : sheetOf p y = i + bitFun (d.1 + 1) s w a := by
    simp only [sheetOf]
    split_ifs with h
    · exact (hlab a 0 h.ne').2
    · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (i + bitFun (d.1 + 1) s w a) with e | e
      · refine absurd ?_ h
        rw [← e, hsum]
        exact ha
      · exact e.symm
  by_cases hv : (v : ℕ) ∈ l
  · rw [hsheet, add_assoc, bitFun_add_of_mem hs hl hh hal hv]
    split_ifs with h
    · rw [h, hsum]
    · exact by_contra fun h' => h (hlab v q h').2
  · have h0 : ∀ r, (y : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s v r) = 0 := fun r =>
      by_contra fun h => hv (hlab v r h).1
    rw [h0, hp, h0, h0, add_zero, ite_self]

/-- Points of the cover over one point in one sheet agree. -/
theorem eq_of_sheetOf_eq {y y' : tetrahedraSpace (coverList d s)} (h : p y = p y')
    (h' : sheetOf p y = sheetOf p y') : y = y' := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨v, q, rfl⟩ := exists_eq_coverLabel k
  rw [apply_coverLabel hd hs hp, apply_coverLabel hd hs hp, h, h']

/-- Along a lift of a path the sheet changes by the value below. -/
theorem mul_sheetTransport_lift {x x' : tetrahedraSpace d} (γ : Path x x')
    {y y' : tetrahedraSpace (coverList d s)} (δ : Path y y') (hδ : ∀ t, p (δ t) = γ t) :
    Multiplicative.ofAdd (sheetOf p y) * (sheetTransport hs).toFun γ =
      Multiplicative.ofAdd (sheetOf p y') := by
  have h := mul_sheetTransport hs γ (fun t => sheetOf p (δ t)) fun t => ?_
  · simpa only [δ.source, δ.target] using h
  simp only [← hδ]
  set a := topLabel (p (δ t))
  have hat : (δ t : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s a (sheetOf p (δ t))) =
      (p (δ t) : Fin (d.1 + 1) → ℝ) a := by
    obtain ⟨l, hl, hlm⟩ := exists_member (p (δ t))
    have hself : bitFun (d.1 + 1) s a a = 0 := by
      simpa using bitFun_add_of_mem hs hl (hlm a (topLabel_pos _).ne') (hlm a (topLabel_pos _).ne')
        (hlm a (topLabel_pos _).ne')
    rw [apply_coverLabel hd hs hp, if_pos]
    rw [hself, add_zero]
  have hc : Continuous fun u =>
      (δ u : Fin ((coverList d s).1 + 1) → ℝ) (coverLabel d s a (sheetOf p (δ t))) :=
    (continuous_apply _).comp (continuous_subtype_val.comp δ.continuous)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((topLabel_pos _).trans_eq hat.symm))]
    with u hu
  rw [apply_coverLabel hd hs hp] at hu
  split_ifs at hu with he
  · obtain ⟨l, hl, hlm⟩ := exists_member (p (δ u))
    have hau := hlm a hu.ne'
    have hbu := hlm _ (topLabel_pos (p (δ u))).ne'
    have h1 := bitFun_add_of_mem hs hl hau hbu hau
    have h2 := bitFun_add_of_mem hs hl hau hau hau
    linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 from rfl])) he - h1 + h2
  · exact absurd hu (lt_irrefl 0)

end Sheets

/-- **The fundamental group of a listed cover**: the covering is injective on it, its image is the
kernel of the homomorphism of the cocycle, and the cover is connected when that is not trivial. -/
theorem exists_cover_sheetHom (hd : IsTetrahedronList d) (hs : isCocycleList d s = true) :
    ∃ p : C(tetrahedraSpace (coverList d s), tetrahedraSpace d), IsCoveringMap p ∧
      Function.Surjective p ∧ (∀ y, Function.Injective (FundamentalGroup.map p y)) ∧
      (∀ y, (FundamentalGroup.map p y).range = (sheetHom hs (p y)).ker) ∧
      ∀ [PathConnectedSpace (tetrahedraSpace d)] {x : tetrahedraSpace d}, sheetHom hs x ≠ 1 →
        PathConnectedSpace (tetrahedraSpace (coverList d s)) := by
  obtain ⟨p, hp, hsurj, hform⟩ := exists_isCoveringMap_coverList hd hs
  have hend : ∀ {x x' : tetrahedraSpace d} (γ : Path x x') (y : tetrahedraSpace (coverList d s)),
      p y = x → ∃ (y' : _) (δ : Path y y'), p y' = x' ∧
        (∀ t, p (δ t) = γ t) ∧ Multiplicative.ofAdd (sheetOf p y) * (sheetTransport hs).toFun γ =
          Multiplicative.ofAdd (sheetOf p y') := by
    intro x x' γ y hy
    subst hy
    let Γ := hp.liftPath γ.toContinuousMap y γ.source
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.liftPath_lifts γ.toContinuousMap y γ.source)
    let δ : Path y (Γ 1) := ⟨Γ, hp.liftPath_zero _ _ _, rfl⟩
    have h1 : p (Γ 1) = x' := (hΓ 1).trans γ.target
    refine ⟨Γ 1, δ, h1, hΓ, ?_⟩
    exact mul_sheetTransport_lift hd hs hform γ δ hΓ
  refine ⟨⟨p, hp.continuous⟩, hp, hsurj, fun y => ?_, fun y => ?_, fun {_ x} hne => ?_⟩
  · refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.Quotient.eq.1
        (hp.injective_path_homotopic_map y y (hg.trans (by rfl))))
  · ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      constructor
      · rintro ⟨g', hg'⟩
        induction g' using Path.Homotopic.Quotient.ind with
        | mk δ =>
          have h := mul_sheetTransport_lift hd hs hform (δ.map hp.continuous) δ fun _ => rfl
          rw [MonoidHom.mem_ker, ← hg']
          exact mul_eq_left.1 h
      · intro hg
        obtain ⟨y', δ, hy', hδ, hval⟩ := hend γ y rfl
        rw [show (sheetTransport hs).toFun γ = 1 from hg, mul_one] at hval
        obtain rfl := eq_of_sheetOf_eq hd hs hform hy'.symm (Multiplicative.ofAdd.injective hval)
        exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
          congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hδ))⟩
  · obtain ⟨y₀, hy₀⟩ := hsurj x
    obtain ⟨g, hg⟩ : ∃ g, sheetHom hs x g ≠ 1 := by
      by_contra! h
      exact hne (MonoidHom.ext h)
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨y₁, δ₁, hy₁, -, hval₁⟩ := hend γ y₀ hy₀
      refine ⟨⟨y₀⟩, fun a b => ?_⟩
      suffices ∀ a, Joined a y₀ from (this a).trans (this b).symm
      intro a
      obtain ⟨y', δ, hy', -, -⟩ := hend (PathConnectedSpace.somePath (p a) x) a rfl
      refine Joined.trans ⟨δ⟩ ?_
      by_cases h : sheetOf p y' = sheetOf p y₀
      · rw [eq_of_sheetOf_eq hd hs hform (hy'.trans hy₀.symm) h]
      · refine (eq_of_sheetOf_eq hd hs hform (hy'.trans hy₁.symm) ?_) ▸ Joined.symm ⟨δ₁⟩
        have hne₁ : sheetOf p y₁ ≠ sheetOf p y₀ := fun e => hg (by
          rw [e] at hval₁
          exact mul_eq_left.1 hval₁)
        exact (by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) _ _ _ h hne₁

end NormalSurfaces.Haken

end
