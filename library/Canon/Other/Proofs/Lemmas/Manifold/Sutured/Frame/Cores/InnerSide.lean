import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.RoundedCorner
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SideClasses
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# A part of a body with an edge of greater Euler characteristic

A connected part `0 ≤ w` of a body in the three-sphere, cut off by a transversal level each
component of which reaches the edge, is lowered when the faces of the part together have a greater
Euler characteristic than the edge of the body: its rounded corner is a side inside the body with
connected edge, so with fewer classes, and a lift there spreads over the part along the push.

## Main results

* `Canon.Sutured.isLowered_of_euler_lt`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {k w : SphereThree → ℝ}

/-- A component of a closed set that is open off `Z` reaches `Z`, unless it is the whole sphere. -/
private theorem exists_mem_component_inter {P Z : Set SphereThree} (hP : IsClosed P)
    (ho : IsOpen (P \ Z)) {z : SphereThree} (hz : z ∉ P \ Z) {y : SphereThree} (hy : y ∈ P) :
    (connectedComponentIn P y ∩ Z).Nonempty := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  by_contra hne
  have hsub : connectedComponentIn P y ⊆ P \ Z := fun x hx =>
    ⟨connectedComponentIn_subset _ _ hx, fun hxZ => hne ⟨x, hx, hxZ⟩⟩
  have hcl : IsClosed (connectedComponentIn P y) := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hy))
      (closure_minimal (connectedComponentIn_subset _ _) hP))
  have hop : IsOpen (connectedComponentIn P y) := isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨connectedComponentIn (P \ Z) x, (connectedComponentIn_mono x sdiff_subset).trans_eq
        (connectedComponentIn_eq hx).symm,
      ho.connectedComponentIn, mem_connectedComponentIn (hsub hx)⟩
  exact hz (hsub ((IsClopen.eq_univ ⟨hcl, hop⟩ ⟨y, mem_connectedComponentIn hy⟩).ge (mem_univ z)))

/-- The outside of the part, with the rest of the body, is connected. -/
private theorem isPreconnected_outside (hkc : Continuous k) (hwc : Continuous w)
    (hE : IsConnected {x | k x = 0})
    (hmeet : ∀ x, 0 ≤ k x → w x = 0 →
      (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | w y = 0}) x ∩ {y | k y = 0}).Nonempty) :
    IsPreconnected ({x | k x ≤ 0} ∪ {x | 0 ≤ k x ∧ w x ≤ 0}) := by
  obtain ⟨e, he⟩ := hE.nonempty
  refine isPreconnected_of_forall e fun y hy => ?_
  have hout : ∀ z, k z ≤ 0 → ∃ S ⊆ {x | k x ≤ 0}, z ∈ S ∧ e ∈ S ∧ IsPreconnected S := by
    intro z hz
    obtain ⟨u, hu, hu0⟩ := exists_mem_component_inter (P := {x | k x ≤ 0}) (Z := {x | k x = 0})
      (isClosed_le hkc continuous_const)
      (by
        convert isOpen_lt hkc continuous_const (g := fun _ => (0 : ℝ)) using 1
        ext x
        refine ⟨fun h => lt_of_le_of_ne h.1 h.2, fun (h : k x < 0) => ?_⟩
        exact ⟨show k x ≤ 0 from h.le, h.ne⟩)
      (z := e) (fun h => h.2 he) hz
    exact ⟨connectedComponentIn {x | k x ≤ 0} z ∪ {x | k x = 0},
      union_subset (connectedComponentIn_subset _ _) fun x hx => le_of_eq hx,
      .inl (mem_connectedComponentIn hz), .inr he,
      isPreconnected_connectedComponentIn.union u hu hu0 hE.isPreconnected⟩
  rcases hy with hy | hy
  · obtain ⟨S, hS, h1, h2, h3⟩ := hout y hy
    exact ⟨S, hS.trans subset_union_left, h2, h1, h3⟩
  set P := {x | 0 ≤ k x ∧ w x ≤ 0}
  obtain ⟨u, hu, hu0⟩ : (connectedComponentIn P y ∩ {x | k x = 0}).Nonempty := by
    obtain ⟨u, hu, hu'⟩ := exists_mem_component_inter (P := P) (Z := {x | k x = 0 ∨ w x = 0})
      ((isClosed_le continuous_const hkc).inter (isClosed_le hwc continuous_const))
      (by
        convert (isOpen_lt continuous_const hkc (f := fun _ => (0 : ℝ))).inter
          (isOpen_lt hwc continuous_const (g := fun _ => (0 : ℝ))) using 1
        ext x
        exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 fun h' => h.2 (.inl h'.symm),
          lt_of_le_of_ne h.1.2 fun h' => h.2 (.inr h')⟩,
          fun (h : 0 < k x ∧ w x < 0) =>
            ⟨show 0 ≤ k x ∧ w x ≤ 0 from ⟨h.1.le, h.2.le⟩, fun h' => h'.elim h.1.ne' h.2.ne⟩⟩)
      (z := e) (fun h => h.2 (.inl he)) hy
    rcases hu' with hu' | hu'
    · exact ⟨u, hu, hu'⟩
    obtain ⟨v, hv, hv0⟩ := hmeet u (connectedComponentIn_subset _ _ hu).1 hu'
    refine ⟨v, ?_, hv0⟩
    rw [connectedComponentIn_eq hu]
    refine connectedComponentIn_mono u ?_ hv
    rintro x ⟨h1, h2⟩
    exact ⟨h1, le_of_eq h2⟩
  exact ⟨connectedComponentIn P y ∪ {x | k x = 0},
    union_subset ((connectedComponentIn_subset _ _).trans subset_union_right)
      fun x hx => .inl (le_of_eq hx),
    .inr he, .inl (mem_connectedComponentIn hy),
    isPreconnected_connectedComponentIn.union u hu hu0 hE.isPreconnected⟩

/-- A connected part `0 ≤ w` of a body is lowered when its two faces together beat the edge. -/
theorem isLowered_of_euler_lt (hk : Chartwise.IsCompactSide k)
    (hkc : IsConnected {x | 0 ≤ k x}) (hE : IsConnected {x | k x = 0})
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (hreg : ∀ x, 0 ≤ k x → w x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w x ≠ 0)
    (htr : ∀ x, k x = 0 → w x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, w y)) x))
    (hX : IsConnected {x | 0 ≤ k x ∧ 0 ≤ w x})
    (hmeet : ∀ x, 0 ≤ k x → w x = 0 →
      (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | w y = 0}) x ∩ {y | k y = 0}).Nonempty)
    {e a b : ℤ} (he : HasEulerChar ↥{x | k x = 0} e)
    (ha : HasEulerChar ↥{x | k x = 0 ∧ 0 ≤ w x} a)
    (hb : HasEulerChar ↥{x | 0 ≤ k x ∧ w x = 0} b) (hlt : e < a + b) :
    IsLowered k {x | 0 ≤ k x ∧ 0 ≤ w x} := by
  classical
  obtain ⟨h, H, hh, hsub, hH, hH0, hHX, hH1, hHh, hback, hχ⟩ := exists_roundedCorner hk hw hreg htr
  have hhc := hh.contMDiff.continuous
  have hline : ∀ t, Continuous (H t) := fun t => hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  have hc : IsConnected {x | 0 ≤ h x} := by
    refine ⟨⟨H 1 x₀, hH1 x₀ hx₀.1 hx₀.2⟩, isPreconnected_of_forall (H 1 x₀) fun y hy => ?_⟩
    refine ⟨H 1 '' {x | 0 ≤ k x ∧ 0 ≤ w x} ∪ (fun t => H t y) '' Icc (0 : ℝ) 1,
      union_subset (image_subset_iff.2 fun x hx => hH1 x hx.1 hx.2)
        (image_subset_iff.2 fun t ht => hHh y hy t ht), .inl ⟨x₀, hx₀, rfl⟩,
      .inr ⟨0, left_mem_Icc.2 zero_le_one, hH0 y⟩, IsPreconnected.union (H 1 y)
        ⟨y, ⟨(hsub hy).1.le, (hsub hy).2.le⟩, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
        (hX.isPreconnected.image _ (hline 1).continuousOn)
        (isPreconnected_Icc.image _
          (hH.comp (continuous_id.prodMk continuous_const)).continuousOn)⟩
  set M := {x | k x ≤ 0} ∪ {x | 0 ≤ k x ∧ w x ≤ 0}
  have hM : IsPreconnected M :=
    isPreconnected_outside hk.contMDiff.continuous hw.continuous hE hmeet
  have hMh : M ⊆ {x | h x ≤ 0} := fun x hx => by
    show h x ≤ 0
    by_contra! hgt
    obtain ⟨h1, h2⟩ := hsub (show x ∈ {x | 0 ≤ h x} from hgt.le)
    exact hx.elim (fun h' : k x ≤ 0 => h'.not_gt h1) fun h' => h'.2.not_gt h2
  obtain ⟨e₀, he₀⟩ := hE.nonempty
  have he₀M : e₀ ∈ M := .inl (le_of_eq he₀)
  have hout : IsPreconnected {x | h x ≤ 0} := by
    refine isPreconnected_of_forall e₀ fun y hy => ?_
    by_cases hyM : y ∈ M
    · exact ⟨M, hMh, he₀M, hyM, hM⟩
    have hk0 : 0 ≤ k y := le_of_lt (lt_of_not_ge fun h' => hyM (.inl h'))
    have hw0 : 0 ≤ w y := le_of_lt (lt_of_not_ge fun h' => hyM (.inr ⟨hk0, h'⟩))
    obtain ⟨S, hS, hSc, hyS, u, hu, huk, -, hu0⟩ := hback y hk0 hw0 hy
    exact ⟨M ∪ S, union_subset hMh hS, .inl he₀M, .inr hyS,
      hM.union u (hu0.imp le_of_eq fun h' => ⟨huk, le_of_eq h'⟩) hu hSc⟩
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hhE : IsConnected {x | h x = 0} := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ e₀)
        (mem_univ (H 1 x₀)) hhc.continuousOn
        (show (0 : ℝ) ∈ Icc (h e₀) (h (H 1 x₀)) from ⟨hMh he₀M, hH1 x₀ hx₀.1 hx₀.2⟩)
      exact ⟨z, hz⟩
    · rw [show {x | h x = 0} = {x | 0 ≤ h x} ∩ {x | h x ≤ 0} from
        Set.ext fun x => ⟨fun h0 => ⟨ge_of_eq h0, le_of_eq h0⟩,
          fun h0 => le_antisymm h0.2 h0.1⟩]
      exact isPreconnected_inter_of_isClosed_of_union_eq_univ (isClosed_le continuous_const hhc)
        (isClosed_le hhc continuous_const) hc.isPreconnected hout
        (eq_univ_of_forall fun x => le_total 0 (h x))
  obtain ⟨g, hg, ⟨θ, hθ, hθg⟩, hno⟩ := exists_circleMap_of_euler_lt hk hkc hE hh hc hhE
    (fun x hx => (hsub hx).1.le) he (hχ a b ha hb) hlt
  refine ⟨g, hg, ?_, hno⟩
  -- the lift spreads back along the push
  set X := {x | 0 ≤ k x ∧ 0 ≤ w x}
  let G : C(I × X, Circle) := ⟨fun p => g (H (1 - (p.1 : ℝ)) p.2),
    hg.comp_continuous (hH.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))) fun p =>
      (hHX _ p.2.2.1 p.2.2.2 _ ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩).1⟩
  let f : C(X, ℝ) := ⟨fun p => θ (H 1 p), hθ.comp_continuous
    ((hline 1).comp continuous_subtype_val) fun p => hH1 _ p.2.1 p.2.2⟩
  have hG0 : ∀ p, G (0, p) = Circle.exp (f p) := fun p => by
    show g (H (1 - ((0 : I) : ℝ)) p) = Circle.exp (θ (H 1 p))
    rw [Icc.coe_zero, sub_zero, hθg _ (hH1 _ p.2.1 p.2.2)]
  set L := Circle.isCoveringMap_exp.liftHomotopy G f hG0
  refine ⟨fun x => if hx : x ∈ X then L (1, ⟨x, hx⟩) else 0,
    continuousOn_iff_continuous_domRestrict.2 (((L.continuous.comp
      ((continuous_const (y := (1 : I))).prodMk continuous_id))).congr fun x => ?_),
    fun x hx => ?_⟩
  · exact (dif_pos x.2 : (if hx : x.1 ∈ X then L (1, ⟨x.1, hx⟩) else 0) = L (1, x)).symm
  · have h1 := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G f hG0) (1, ⟨x, hx⟩)
    simp only [dif_pos hx]
    refine h1.trans ?_
    show g (H (1 - ((1 : I) : ℝ)) x) = g x
    rw [Icc.coe_one, sub_self, hH0]

end Canon.Sutured

end
