/-
Sides of a sphere in the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushedSide
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface

/-!
# Sides of a sphere in the boundary

On a sphere of the boundary a value for every edge that sums to zero round every face is the
change of values at the vertices. So, when the vertices that are not chosen are joined by edges
between them, values on the edges between chosen vertices that vanish round the faces among these
extend to such a value, and the banded edges have potentials.

## Main definitions

* `PatternedComplex.OnSphere`: the darts of one component of the boundary.
* `PatternedComplex.sideJoin`: joining vertices along edges that do not change sides.

## Main results

* `PatternedComplex.exists_vertexPotential`, `PatternedComplex.hasBandPotential_of_sphere`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- A dart of the boundary in the component of a flag. -/
def OnSphere (φ₀ : C.BoundaryFlag) (d : Fin C.size) : Prop :=
  ∃ h : C.kind d ≠ .glued, flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (⟨d, h⟩, false)

/-- Vertices joined along edges of the component that do not change sides. -/
def sideJoin (φ₀ : C.BoundaryFlag) (t : Fin C.size → Bool) : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun d e => C.vertexSetoid d e ∨
    (C.OnSphere φ₀ d ∧ t d = t (C.next d) ∧ e = C.next d)

variable {C} {φ₀ : C.BoundaryFlag}

/-- Both flags of a dart are of one component. -/
theorem onSphere_of_flag {φ : C.BoundaryFlag}
    (h : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ) : C.OnSphere φ₀ φ.1.1 := by
  refine ⟨φ.1.2, ?_⟩
  obtain ⟨d, _ | _⟩ := φ
  · exact h
  · exact Setoid.trans' _ h (flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm (d, true))

/-- Both flags of a dart of a component are in it. -/
theorem OnSphere.flag {d : Fin C.size} (h : C.OnSphere φ₀ d) (b : Bool) :
    flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (⟨d, h.1⟩, b) := by
  cases b
  · exact h.2
  · exact Setoid.trans' _ h.2 (flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm (_, false))

/-- A component is closed under going along rims. -/
theorem onSphere_next_iff {d : Fin C.size} : C.OnSphere φ₀ (C.next d) ↔ C.OnSphere φ₀ d := by
  constructor
  · rintro ⟨h, hf⟩
    have hd : C.kind d ≠ .glued := (kind_next_ne_iff d).1 h
    have := flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm (⟨C.next d, h⟩, false)
    rw [cornerPerm_next ⟨d, hd⟩] at this
    exact onSphere_of_flag (Setoid.trans' _ hf this)
  · rintro h
    have := flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm (⟨d, h.1⟩, true)
    rw [cornerPerm_head] at this
    exact onSphere_of_flag (Setoid.trans' _ (h.flag true) this)

/-- A component is closed under going across edges. -/
theorem onSphere_boundaryMate_iff {d : Fin C.size} :
    C.OnSphere φ₀ (C.boundaryMate d) ↔ C.OnSphere φ₀ d := by
  suffices ∀ e, C.OnSphere φ₀ e → C.OnSphere φ₀ (C.boundaryMate e) from
    ⟨fun h => boundaryMate_boundaryMate d ▸ this _ h, this d⟩
  exact fun e h => onSphere_of_flag (Setoid.trans' _ h.2
    (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm (⟨e, h.1⟩, false)))

/-- A component with lakes has only lakes. -/
theorem OnSphere.kind (hsep : C.HasSeparateCaps) (h₀ : C.kind φ₀.1.1 = .lake) {d : Fin C.size}
    (h : C.OnSphere φ₀ d) : C.kind d = .lake :=
  (hsep.kind_eq_of_flagSetoid h.2).trans h₀

/-- One vertex lies in one component. -/
theorem OnSphere.of_vertexSetoid (hreg : C.HasRegularVertices) {d e : Fin C.size}
    (hd : C.OnSphere φ₀ d) (he : C.kind e ≠ .glued) (h : C.vertexSetoid d e) :
    C.OnSphere φ₀ e :=
  ⟨he, Setoid.trans' _ hd.2 (circleSetoid_le
    (flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm)
    (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm)
    (hreg (⟨d, hd.1⟩, false) (⟨e, he⟩, false) h))⟩

open Classical in
/-- A value at a vertex taken at a dart of the component there. -/
noncomputable def atVertex (φ₀ : C.BoundaryFlag) {α : Type*} [Zero α] (f : Fin C.size → α)
    (d : Fin C.size) : α :=
  if hd : ∃ e, C.OnSphere φ₀ e ∧ C.vertexSetoid d e then f hd.choose else 0

/-- The value at a vertex, when it does not depend on the dart. -/
theorem atVertex_eq {α : Type*} [Zero α] {f : Fin C.size → α}
    (hf : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → C.vertexSetoid d e → f d = f e)
    {d e : Fin C.size} (he : C.OnSphere φ₀ e) (h : C.vertexSetoid d e) :
    atVertex φ₀ f d = f e := by
  have hd : ∃ e, C.OnSphere φ₀ e ∧ C.vertexSetoid d e := ⟨e, he, h⟩
  rw [atVertex, dif_pos hd]
  exact hf _ _ hd.choose_spec.1 he (Setoid.trans' _ (Setoid.symm' _ hd.choose_spec.2) h)

/-- The value at a vertex depends only on the vertex. -/
theorem atVertex_congr {α : Type*} [Zero α] {f : Fin C.size → α}
    (hf : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → C.vertexSetoid d e → f d = f e)
    {d e : Fin C.size} (h : C.vertexSetoid d e) : atVertex φ₀ f d = atVertex φ₀ f e := by
  by_cases hd : ∃ x, C.OnSphere φ₀ x ∧ C.vertexSetoid d x
  · obtain ⟨x, hx, hdx⟩ := hd
    rw [atVertex_eq hf hx hdx,
      atVertex_eq hf hx (Setoid.trans' _ (Setoid.symm' _ h) hdx)]
  · have he : ¬ ∃ x, C.OnSphere φ₀ x ∧ C.vertexSetoid e x :=
      fun ⟨x, hx, hex⟩ => hd ⟨x, hx, Setoid.trans' _ h hex⟩
    rw [atVertex, atVertex, dif_neg hd, dif_neg he]

/-- **On a sphere closed values on the edges have potentials at the vertices.** -/
theorem exists_vertexPotential (hreg : C.HasRegularVertices) (hS : C.IsSphereAt φ₀)
    {W : Fin C.size → ZMod 2} (hmate : ∀ d, W (C.boundaryMate d) = W d)
    (hrim : ∀ d, ∑ e ∈ C.regionDarts d, W e = 0) :
    ∃ a : Fin C.size → ZMod 2, (∀ d e, C.vertexSetoid d e → a d = a e) ∧
      ∀ d, C.OnSphere φ₀ d → W d = a d + a (C.next d) := by
  classical
  obtain ⟨g, hg⟩ := exists_rimPrimitive_of_sum hrim
  let c : C.BoundaryFlag → ZMod 2 := fun φ => W φ.1.1
  have hc : IsCochain C.endPerm C.matePerm c :=
    ⟨fun φ => (CharTwo.neg_eq _).symm, fun φ => hmate _⟩
  have hcl : FlagSurface.IsClosed C.endPerm C.cornerPerm c := by
    refine isClosed_of_exists (P := fun φ => g (C.tailDart φ))
      (fun φ => congrArg g (tailDart_cornerPerm φ)) fun φ => ?_
    obtain ⟨d, _ | _⟩ := φ <;>
      simp only [c, endPerm_apply, tailDart, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, hg, CharTwo.sub_eq_add] <;>
      generalize g d.1 = u, W d.1 = v <;> revert u v <;> decide
  obtain ⟨Q, hQ₁, hQ₂, hQ₀⟩ :=
    isExact_of_eulerChar_eq_two (FlagMove.isFlagSurface_component C.isFlagSurface_boundary φ₀)
      (FlagMove.isConnected_component C.endPerm C.cornerPerm C.matePerm φ₀)
      ⟨fun x => hc.apply₀ x.1, fun x => hc.apply₂ x.1⟩
      (FlagMove.isClosed_component hcl φ₀) hS
  let f : Fin C.size → ZMod 2 := fun d =>
    if h : C.OnSphere φ₀ d then Q ⟨(⟨d, h.1⟩, false), h.2⟩ else 0
  have hcircle : ∀ x y : C.BoundaryFlag, circleSetoid C.cornerPerm C.matePerm x y →
      ∀ hx : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ x,
      ∀ hy : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ y,
        Q ⟨x, hx⟩ = Q ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      intro hx hy
      rcases huv with rfl | rfl
      · exact (hQ₁ ⟨u, hx⟩).symm
      · exact (hQ₂ ⟨u, hx⟩).symm
    | refl => exact fun _ _ => rfl
    | symm _ _ _ ih => exact fun hx hy => (ih hy hx).symm
    | trans u v w huv _ ih ih' =>
      intro hx hy
      have hv : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ v :=
        Setoid.trans' _ hx (circleSetoid_le
          (flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm)
          (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm) huv)
      exact (ih hx hv).trans (ih' hv hy)
  have hf : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → C.vertexSetoid d e → f d = f e := by
    intro d e hd he h
    simp only [f, dif_pos hd, dif_pos he]
    exact hcircle _ _ (hreg (⟨d, hd.1⟩, false) (⟨e, he.1⟩, false) h) _ _
  refine ⟨atVertex φ₀ f, fun d e h => atVertex_congr hf h, fun d hd => ?_⟩
  have hn : C.OnSphere φ₀ (C.next d) := onSphere_next_iff.2 hd
  rw [atVertex_eq hf hd (Setoid.refl' _ _), atVertex_eq hf hn (Setoid.refl' _ _)]
  simp only [f, dif_pos hd, dif_pos hn]
  have h₀ := hQ₀ ⟨(⟨d, hd.1⟩, false), hd.2⟩
  have h₁ := hQ₁ ⟨(⟨d, hd.1⟩, true), hd.flag true⟩
  refine h₀.trans ?_
  rw [CharTwo.sub_eq_add, add_comm]
  exact congrArg (_ + ·) h₁.symm

/-- Values on banded edges that pass over flips and glued pairs are constant on their classes. -/
theorem band_eq_of_circleSetoid {t : Fin C.size → Bool} (ht : C.IsVertexSide t)
    {w : Fin C.size → ZMod 2} (hwflip : ∀ d, C.SideBand t d → w (C.flip d) = w d)
    (hwglue : ∀ d, C.SideBand t d → C.kind d = .glued → w (C.glue d) = w d)
    {d e : Fin C.size} (hd : C.SideBand t d) (h : circleSetoid C.flip C.glue d e) :
    C.SideBand t e ∧ w e = w d := by
  classical
  let T : Setoid (Fin C.size) := Setoid.ker fun x => if C.SideBand t x then some (w x) else none
  have hle : circleSetoid C.flip C.glue ≤ T := by
    refine circleSetoid_le (fun x => ?_) fun x => ?_ <;> show (ite _ _ _) = ite _ _ _
    · simp only [ht.sideBand_flip]
      split
      · next hb => rw [hwflip x hb]
      · rfl
    · simp only [ht.sideBand_glue]
      split
      · next hb =>
        by_cases hk : C.kind x = .glued
        · rw [hwglue x hb hk]
        · rw [C.glue_eq_self hk]
      · rfl
  have he : (if C.SideBand t d then some (w d) else none) =
      if C.SideBand t e then some (w e) else none := hle h
  rw [if_pos hd] at he
  by_cases hb : C.SideBand t e
  · rw [if_pos hb] at he
    exact ⟨hb, (Option.some.inj he).symm⟩
  · rw [if_neg hb] at he
    cases he

/-- A functional of sums over rims is a sum against its values summed over rims. -/
theorem dual_sum_regionDarts (f : Module.Dual (ZMod 2) (Fin C.size → ZMod 2))
    (F : Fin C.size → ZMod 2) :
    f (fun d => ∑ e ∈ C.regionDarts d, F e) =
      ∑ e, F e * ∑ d ∈ C.regionDarts e, f (fun x => if d = x then 1 else 0) := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ f]
  simp only [Finset.mul_sum, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e => C.regionDarts e)]
  intro x y
  simp only [mem_regionDarts, Finset.mem_univ, true_and, and_true]
  exact Perm.sameCycle_comm

/-- A value of the rims that agrees across the edges off the side is one value at each corner off
the side. -/
theorem eq_of_vertexSetoid_off_side {t : Fin C.size → Bool} (ht : C.IsVertexSide t)
    (hreg : C.HasRegularVertices) {H : Fin C.size → ZMod 2}
    (hHrim : ∀ d e, C.SameRegion d e → H e = H d)
    (hmateH : ∀ k, C.OnSphere φ₀ k ∧ ¬ C.SideBand t k → H (C.boundaryMate k) = H k)
    {d e : Fin C.size} (hd : C.OnSphere φ₀ d) (he : C.OnSphere φ₀ e) (htd : t d = false)
    (h : C.vertexSetoid d e) : H d = H e := by
  classical
  let K : Fin C.size → Prop := C.OnSphere φ₀
  have hc := hreg (⟨d, hd.1⟩, false) (⟨e, he.1⟩, false) h
  suffices ∀ x y : C.BoundaryFlag, circleSetoid C.cornerPerm C.matePerm x y →
      flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ x → t (C.tailDart x) = false →
      H x.1.1 = H y.1.1 ∧ flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ y ∧
        t (C.tailDart y) = false from (this _ _ hc hd.2 htd).1
  intro x y hxy
  let T : Setoid C.BoundaryFlag := Setoid.ker fun z : C.BoundaryFlag =>
    (flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ z,
      t (C.tailDart z), if flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ z ∧
        t (C.tailDart z) = false then H z.1.1 else 0)
  have hstepc : ∀ z, T z (C.cornerPerm z) := fun z => by
    have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.cornerPerm z) ↔
        flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ z :=
      FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) φ₀ z
    have h2 : H (C.cornerPerm z).1.1 = H z.1.1 := by
      obtain ⟨z, _ | _⟩ := z
      · rw [cornerPerm_tail]
        exact hHrim _ _ (Perm.SameCycle.symm ⟨1, by simp⟩)
      · rw [cornerPerm_head]
        exact hHrim _ _ ⟨1, by simp⟩
    show (_, _, _) = (_, _, _)
    simp only [tailDart_cornerPerm, h1, h2]
  have hstepm : ∀ z, T z (C.matePerm z) := fun z => by
    have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.matePerm z) ↔
        flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ z :=
      FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ z
    have h2 : t (C.tailDart (C.matePerm z)) = t (C.tailDart z) :=
      (ht.vertex _ _ (vertexSetoid_tailDart (circleSetoid_right _ _ z))).symm
    show (_, _, _) = (_, _, _)
    simp only [h1, h2]
    split
    · next hz =>
      have hK : K z.1.1 := onSphere_of_flag hz.1
      have hnb : ¬ C.SideBand t z.1.1 := fun hb => by
        obtain ⟨z, _ | _⟩ := z
        · exact Bool.false_ne_true (hz.2.symm.trans hb.1)
        · exact Bool.false_ne_true (hz.2.symm.trans hb.2.1)
      rw [matePerm_apply, hmateH _ ⟨hK, hnb⟩]
    · rfl
  intro hx htx
  have hT : T x y := circleSetoid_le hstepc hstepm hxy
  have hy₁ : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ y :=
    (iff_of_eq (congrArg Prod.fst hT)).1 hx
  have hy₂ : t (C.tailDart y) = false :=
    (congrArg (fun p => p.2.1) hT).symm.trans htx
  refine ⟨?_, hy₁, hy₂⟩
  have := congrArg (fun p => p.2.2) hT
  simpa [hx, htx, hy₁, hy₂] using this

/-- Such a value is one value off the side, as the vertices there are joined. -/
theorem exists_value_off_side {t : Fin C.size → Bool} (ht : C.IsVertexSide t)
    (hconn : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = false → t e = false →
      C.sideJoin φ₀ t d e)
    {H : Fin C.size → ZMod 2} (hHrim : ∀ d e, C.SameRegion d e → H e = H d)
    (hcorner : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = false → C.vertexSetoid d e →
      H d = H e) :
    ∃ h₁, ∀ d, C.OnSphere φ₀ d → t d = false → H d = h₁ := by
  classical
  let K : Fin C.size → Prop := C.OnSphere φ₀
  let val : Fin C.size → ZMod 2 := fun d => if t d = false then atVertex φ₀ (fun e =>
    if t e = false then H e else 0) d else 0
  have hfval : ∀ d e, K d → K e → C.vertexSetoid d e →
      (if t d = false then H d else 0) = if t e = false then H e else 0 := fun d e hd he h => by
    rw [← ht.vertex d e h]
    split
    · next htd => exact hcorner d e hd he htd h
    · rfl
  have hval : ∀ d, K d → t d = false → val d = H d := fun d hd htd => by
    simp only [val, if_pos htd]
    rw [atVertex_eq hfval hd (Setoid.refl' _ _), if_pos htd]
  have hjoin : ∀ d e, C.sideJoin φ₀ t d e → val d = val e ∧ t d = t e := by
    intro d e h
    induction h with
    | rel a b hab =>
      rcases hab with hv | ⟨ha, htab, rfl⟩
      · refine ⟨?_, ht.vertex a b hv⟩
        simp only [val, ht.vertex a b hv, atVertex_congr hfval hv]
      · refine ⟨?_, htab⟩
        by_cases hta : t a = false
        · rw [hval a ha hta, hval _ (onSphere_next_iff.2 ha) (htab ▸ hta)]
          exact (hHrim _ _ ⟨1, by simp⟩).symm
        · simp only [val, if_neg hta, ← htab]
    | refl => exact ⟨rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  by_cases hex : ∃ d, K d ∧ t d = false
  · obtain ⟨d, hd, htd⟩ := hex
    exact ⟨H d, fun e he hte => by
      rw [← hval d hd htd, ← hval e he hte, (hjoin d e (hconn d e hd he htd hte)).1]⟩
  · exact ⟨0, fun d hd htd => absurd ⟨d, hd, htd⟩ hex⟩

/-- Values on banded edges closed round the faces of the side sum to zero against such a value. -/
theorem sum_band_mul_eq_zero (hsep : C.HasSeparateCaps) (h₀ : C.kind φ₀.1.1 = .lake)
    {t : Fin C.size → Bool} {w wK H : Fin C.size → ZMod 2}
    (hwK : ∀ e, C.OnSphere φ₀ e → C.SideBand t e → wK e = w e)
    (hwK0 : ∀ e, ¬ C.OnSphere φ₀ e → wK e = 0) (hsum0 : ∑ d, wK d = 0)
    (hwrim : ∀ d, C.kind d = .lake → (∀ e ∈ C.regionDarts d, C.SideBand t e) →
      ∑ e ∈ C.regionDarts d, w e = 0)
    (hHrim : ∀ d e, C.SameRegion d e → H e = H d) {h₁ : ZMod 2}
    (hh₁ : ∀ d, C.OnSphere φ₀ d → t d = false → H d = h₁) :
    ∑ e, wK e * H e = 0 := by
  classical
  let K : Fin C.size → Prop := C.OnSphere φ₀
  have hsplit : ∑ e, wK e * H e = ∑ e, wK e * (H e + h₁) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, add_zero]
  rw [hsplit]
  let π : Fin C.size → Quotient (Perm.SameCycle.setoid C.next) := fun e => Quotient.mk _ e
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_eq_zero fun q _ => ?_
  induction q using Quotient.ind with
  | _ d =>
    have hfib : (Finset.univ.filter fun e => π e = Quotient.mk _ d) = C.regionDarts d := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_regionDarts]
      exact ⟨fun h => Perm.SameCycle.symm (Quotient.exact h),
        fun h => Quotient.sound (Perm.SameCycle.symm h)⟩
    rw [hfib, Finset.sum_congr rfl fun e he => by rw [hHrim d e (mem_regionDarts.1 he)],
      ← Finset.sum_mul]
    by_cases hall : K d ∧ ∀ e ∈ C.regionDarts d, C.SideBand t e
    · have hKrim : ∀ e ∈ C.regionDarts d, K e := fun e he => by
        obtain ⟨n, rfl⟩ := (mem_regionDarts.1 he).exists_nat_pow_eq
        clear he
        induction n with
        | zero => exact hall.1
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact onSphere_next_iff.2 ih
      rw [show ∑ e ∈ C.regionDarts d, wK e = ∑ e ∈ C.regionDarts d, w e from
        Finset.sum_congr rfl fun e he => hwK e (hKrim e he) (hall.2 e he),
        hwrim d (OnSphere.kind hsep h₀ hall.1) hall.2, zero_mul]
    · by_cases hd : K d
      · simp only [hd, true_and, not_forall] at hall
        obtain ⟨e, he, hb⟩ := hall
        have hKe : K e := by
          obtain ⟨n, rfl⟩ := (mem_regionDarts.1 he).exists_nat_pow_eq
          clear he hb
          induction n with
          | zero => exact hd
          | succ n ih => rw [pow_succ', Perm.mul_apply]; exact onSphere_next_iff.2 ih
        have hHd : H d = h₁ := by
          rw [← hHrim d e (mem_regionDarts.1 he)]
          by_cases hte : t e = false
          · exact hh₁ e hKe hte
          · have htn : t (C.next e) = false := by
              by_contra hn
              exact hb ⟨by simpa using hte, by simpa using hn,
                ⟨e, hKe.1, Setoid.refl' _ _⟩⟩
            rw [← hh₁ _ (onSphere_next_iff.2 hKe) htn]
            exact (hHrim _ _ ⟨1, by simp⟩).symm
        rw [hHd, CharTwo.add_self_eq_zero, mul_zero]
      · have : ∀ e ∈ C.regionDarts d, wK e = 0 := fun e he => hwK0 e fun hk => by
          obtain ⟨n, rfl⟩ := (mem_regionDarts.1 he).exists_nat_pow_eq
          apply hd
          have hback : ∀ n : ℕ, K ((C.next ^ n) d) → K d := by
            intro n
            induction n with
            | zero => exact id
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply]
              exact fun h => ih (onSphere_next_iff.1 h)
          exact hback n hk
        rw [Finset.sum_eq_zero this, zero_mul]

/-- The change of a value of vertices along an edge is that along its class. -/
theorem edgeSum_eq_of_circleSetoid {a : Fin C.size → ZMod 2}
    (ha : ∀ d e, C.vertexSetoid d e → a d = a e) {d e : Fin C.size}
    (h : circleSetoid C.flip C.glue d e) : a d + a (C.next d) = a e + a (C.next e) :=
  circleSetoid_le (r := Setoid.ker fun x => a x + a (C.next x)) (fun x => by
        show a x + a (C.next x) = a (C.flip x) + a (C.next (C.flip x))
        rw [ha (C.flip x) (C.next x) (vertexSetoid_rot _), next_flip,
          ← ha x (C.rot x) (vertexSetoid_rot x), add_comm])
      (fun x => by
        show a x + a (C.next x) = a (C.glue x) + a (C.next (C.glue x))
        by_cases hk : C.kind x = .glued
        · rw [ha _ _ (vertexSetoid_glue hk)]
          have h' := vertexSetoid_glue (d := C.glue x) (by rw [C.kind_glue, hk])
          rw [C.glue_glue] at h'
          rw [← ha _ _ h', add_comm]
        · rw [C.glue_eq_self hk]) h

/-- **Bands on a sphere have potentials** when the vertices off the chosen side are joined along
their edges. -/
theorem hasBandPotential_of_sphere {t : Fin C.size → Bool} (ht : C.IsVertexSide t)
    (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) (h₀ : C.kind φ₀.1.1 = .lake)
    (hS : C.IsSphereAt φ₀)
    (hsupp : ∀ d, t d = true → C.kind d ≠ .glued → C.OnSphere φ₀ d)
    (hconn : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = false → t e = false →
      C.sideJoin φ₀ t d e) :
    C.HasBandPotential t := by
  classical
  intro w hwflip hwglue hwrim
  have hwclass : ∀ d e, C.SideBand t d → circleSetoid C.flip C.glue d e →
      C.SideBand t e ∧ w e = w d := fun d e => band_eq_of_circleSetoid ht hwflip hwglue
  let K : Fin C.size → Prop := C.OnSphere φ₀
  let free : Fin C.size → Prop := fun d => K d ∧ ¬ C.SideBand t d
  let wK : Fin C.size → ZMod 2 := fun d => if K d ∧ C.SideBand t d then w d else 0
  have hKband : ∀ d, K d → (C.SideBand t (C.boundaryMate d) ↔ C.SideBand t d) ∧
      (C.SideBand t d → w (C.boundaryMate d) = w d) := fun d hd => by
    refine ⟨⟨fun hb => (hwclass _ _ hb (Setoid.symm' _ (circleSetoid_boundaryMate d))).1,
      fun hb => (hwclass _ _ hb (circleSetoid_boundaryMate d)).1⟩,
      fun hb => (hwclass _ _ hb (circleSetoid_boundaryMate d)).2⟩
  have hwK : ∀ d, wK (C.boundaryMate d) = wK d := fun d => by
    simp only [wK, K, onSphere_boundaryMate_iff]
    by_cases hd : C.OnSphere φ₀ d
    · simp only [hd, true_and, (hKband d hd).1]
      split
      · next hb => exact (hKband d hd).2 hb
      · rfl
    · simp [hd]
  have hsum0 : ∑ d, wK d = 0 := by
    refine Finset.sum_involution (fun d _ => C.boundaryMate d)
      (fun d _ => by rw [hwK]; exact CharTwo.add_self_eq_zero _) (fun d _ hd => ?_)
      (fun _ _ => Finset.mem_univ _) fun d _ => boundaryMate_boundaryMate d
    refine boundaryMate_ne fun hk => hd ?_
    simp only [wK]
    exact if_neg fun h => h.1.1 hk
  let E : (Fin C.size → ZMod 2) →ₗ[ZMod 2] (Fin C.size → ZMod 2) :=
    { toFun := fun u d => ∑ e ∈ C.regionDarts d,
        if free e then u e + u (C.boundaryMate e) else 0
      map_add' := fun u v => funext fun d => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by split <;> ring
      map_smul' := fun a u => funext fun d => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by split <;> ring }
  let target : Fin C.size → ZMod 2 := fun d => ∑ e ∈ C.regionDarts d, wK e
  obtain ⟨u, hu⟩ : target ∈ LinearMap.range E := by
    by_contra hne
    obtain ⟨f, hfne, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    let H : Fin C.size → ZMod 2 := fun e =>
      ∑ d ∈ C.regionDarts e, f (fun x => if d = x then 1 else 0)
    have hswap : ∀ F : Fin C.size → ZMod 2,
        f (fun d => ∑ e ∈ C.regionDarts d, F e) = ∑ e, F e * H e := dual_sum_regionDarts f
    have hHrim : ∀ d e, C.SameRegion d e → H e = H d := fun d e h => by
      refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simp only [mem_regionDarts]
      exact ⟨h.trans, h.symm.trans⟩
    have hmateH : ∀ k, free k → H (C.boundaryMate k) = H k := by
      intro k hk
      have h0 : f (E (Pi.single k 1)) = 0 :=
        (Submodule.mem_bot _).1 (hf ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self E _))
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, hswap] at h0
      have hfree : free (C.boundaryMate k) :=
        ⟨onSphere_boundaryMate_iff.2 hk.1, fun hb => hk.2 ((hKband k hk.1).1.1 hb)⟩
      have hne : C.boundaryMate k ≠ k := boundaryMate_ne hk.1.1
      rw [Finset.sum_eq_add k (C.boundaryMate k) hne.symm (fun x _ hx => ?_) (by simp) (by simp)]
        at h0
      · simp only [if_pos hk, if_pos hfree, boundaryMate_boundaryMate, Pi.single_eq_same,
          Pi.single_eq_of_ne hne, add_zero, zero_add, one_mul] at h0
        exact (CharTwo.add_eq_zero.1 h0).symm
      · have hx' : C.boundaryMate x ≠ k := fun e => hx.2 (by rw [← e, boundaryMate_boundaryMate])
        simp [Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx']
    obtain ⟨h₁, hh₁⟩ := exists_value_off_side ht hconn hHrim fun d e hd he htd h =>
      eq_of_vertexSetoid_off_side ht hreg hHrim hmateH hd he htd h
    refine hfne ?_
    simp only [target]
    rw [hswap]
    exact sum_band_mul_eq_zero hsep h₀ (fun e hK hb => if_pos ⟨hK, hb⟩)
      (fun e hK => if_neg fun h => hK h.1) hsum0 hwrim hHrim hh₁
  let W : Fin C.size → ZMod 2 := fun e =>
    wK e + if free e then u e + u (C.boundaryMate e) else 0
  have hWmate : ∀ d, W (C.boundaryMate d) = W d := fun d => by
    simp only [W, hwK, boundaryMate_boundaryMate]
    refine congrArg (wK d + ·) ?_
    by_cases hd : K d
    · simp only [free, K, onSphere_boundaryMate_iff, (hKband d hd).1, add_comm (u d)]
    · have hd' : ¬ free d := fun h => hd h.1
      have hd'' : ¬ free (C.boundaryMate d) := fun h => hd (onSphere_boundaryMate_iff.1 h.1)
      rw [if_neg hd', if_neg hd'']
  obtain ⟨a, ha, haW⟩ := exists_vertexPotential hreg hS hWmate fun d => by
    have := congrFun hu d
    simp only [E, target, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp only [W, Finset.sum_add_distrib, this]
    exact CharTwo.add_self_eq_zero _
  refine ⟨a, ha, fun d hd => ?_⟩
  obtain ⟨e, he, hde⟩ := hd.2.2
  obtain ⟨hbe, hwe⟩ := hwclass d e hd hde
  have hKe : K e := hsupp e hbe.1 he
  have hWe : W e = w e := by
    simp only [W, wK, free, hKe, hbe, and_self, if_true, not_true_eq_false, and_false, if_false,
      add_zero]
  rw [← hwe, ← hWe, haW e hKe, edgeSum_eq_of_circleSetoid ha hde]

end NormalSurfaces.Knottedness.PatternedComplex
