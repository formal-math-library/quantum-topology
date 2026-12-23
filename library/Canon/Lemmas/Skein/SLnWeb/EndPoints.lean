/-
Isotopies keep the height order of the end points of an n-web.
-/
import Canon.Skein.SLn.Web

/-!
# The end points of an `n`-web

An isotopy moves the end points of a web on their walls without changing the order of their heights
or their states.

## Main results

* `Skein.FramedWeb.Isotopic.exists_equiv_ends`: the height order is invariant under isotopy.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-! ### The ends of a family of webs -/

section Family

variable {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- In a family of webs with `n ≥ 2` an end stays on the walls or off them, since an end in the
interior always meets another one. -/
theorem boundary_of_family [T2Space S] (hn : 2 ≤ n)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (he : ∀ x, Continuous fun u => (endFrame (e u) x).proj) {x : Fin nE × Bool} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : (endFrame (e u) x).proj.1 ∈ I.boundary S)
    (hv : v ∈ Icc (0 : ℝ) 1) : (endFrame (e v) x).proj.1 ∈ I.boundary S := by
  have hi : ∀ w ∈ Icc (0 : ℝ) 1, (endFrame (e w) x).proj.1 ∈ I.interior S →
      ∃ y ≠ x, (endFrame (e w) y).proj = (endFrame (e w) x).proj := fun w hw hxw => by
    obtain ⟨y, hy, hyx⟩ := exists_ne_of_one_lt_ncard
      (one_lt_two.trans_le (hn.trans_eq ((h w hw).2.2.2.2.2.2.2 x hxw).1.symm)) x
    exact ⟨y, hyx, hy⟩
  have hb : ∀ w ∈ Icc (0 : ℝ) 1, (endFrame (e w) x).proj.1 ∈ I.boundary S →
      ∀ y ≠ x, (endFrame (e w) y).proj ≠ (endFrame (e w) x).proj := fun w hw hxw y hyx hy =>
    hyx ((h w hw).2.2.2.2.2.2.1 y x (hy ▸ hxw) hxw (by rw [hy]) (by rw [hy]))
  have key := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    {w | (endFrame (e w) x).proj.1 ∈ I.interior S}
    {w | ∀ y ≠ x, (endFrame (e w) y).proj ≠ (endFrame (e w) x).proj}
    ((I.isOpen_interior (n := ∞) (by simp)).preimage (continuous_fst.comp (he x))) ?_ ?_ ?_
  · rcases key with hk | hk
    · exact absurd hx ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hk hu))
    · refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_left fun hxv => ?_
      obtain ⟨y, hyx, hy⟩ := hi v hv hxv
      exact hk hv y hyx hy
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun y => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (he y) (he x)
  · exact fun w hw => (I.isInteriorPoint_or_isBoundaryPoint _).imp id (hb w hw)
  · refine eq_empty_iff_forall_notMem.2 fun w ⟨hw, hw1, hw2⟩ => ?_
    obtain ⟨y, hyx, hy⟩ := hi w hw hw1
    exact hw2 y hyx hy

/-- In a family of webs with `n ≥ 2` an end on a wall stays on this wall. -/
theorem connectedComponentIn_of_family [T2Space S] (hn : 2 ≤ n)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (he : ∀ x, Continuous fun u => (endFrame (e u) x).proj) {x : Fin nE × Bool} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : (endFrame (e u) x).proj.1 ∈ I.boundary S)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (I.boundary S) (endFrame (e u) x).proj.1 =
      connectedComponentIn (I.boundary S) (endFrame (e v) x).proj.1 :=
  connectedComponentIn_eq <| (isPreconnected_Icc.image _
    (continuous_fst.comp (he x)).continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hu)
    (by rintro _ ⟨w, hw, rfl⟩; exact boundary_of_family hn h he hu hx hw) (mem_image_of_mem _ hv)

/-- In a family of webs with `n ≥ 2` the order of the heights of two ends on one wall is kept. -/
theorem height_lt_of_family [T2Space S] (hn : 2 ≤ n)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (he : ∀ x, Continuous fun u => (endFrame (e u) x).proj) {x y : Fin nE × Bool} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : (endFrame (e u) x).proj.1 ∈ I.boundary S)
    (hy : (endFrame (e u) y).proj.1 ∈ I.boundary S)
    (hxy : connectedComponentIn (I.boundary S) (endFrame (e u) x).proj.1 =
      connectedComponentIn (I.boundary S) (endFrame (e u) y).proj.1)
    (hlt : (endFrame (e u) x).proj.2 < (endFrame (e u) y).proj.2) (hv : v ∈ Icc (0 : ℝ) 1) :
    (endFrame (e v) x).proj.2 < (endFrame (e v) y).proj.2 := by
  have hne : ∀ w ∈ Icc (0 : ℝ) 1, (endFrame (e w) x).proj.2 ≠ (endFrame (e w) y).proj.2 :=
    fun w hw hw' => by
      have := (h w hw).2.2.2.2.2.2.1 x y (boundary_of_family hn h he hu hx hw)
        (boundary_of_family hn h he hu hy hw)
        ((connectedComponentIn_of_family hn h he hu hx hw).symm.trans
          (hxy.trans (connectedComponentIn_of_family hn h he hu hy hw))) hw'
      exact hlt.ne (by rw [this])
  have hc : ∀ z, Continuous fun w => (endFrame (e w) z).proj.2 := fun z =>
    continuous_snd.comp (he z)
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    {w | (endFrame (e w) x).proj.2 < (endFrame (e w) y).proj.2}
    {w | (endFrame (e w) y).proj.2 < (endFrame (e w) x).proj.2}
    (isOpen_lt (hc x) (hc y)) (isOpen_lt (hc y) (hc x)) (fun w hw => (hne w hw).lt_or_gt)
    (eq_empty_iff_forall_notMem.2 fun w hw =>
      lt_asymm (a := (endFrame (e w) x).proj.2) hw.2.1 hw.2.2) with hk | hk
  · exact hk hv
  · exact absurd hlt (lt_asymm (hk hu))

end Family

/-- The ends on the walls of parametrised edges are the end points. -/
theorem IsWebParam.bijective_ends {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e)
    (s : Fin nE → Bool → Fin n) :
    Function.Bijective fun x : {x // (endFrame e x).proj.1 ∈ I.boundary S} =>
      (⟨(endFrame e x.1).proj, mem_iUnion.2 ⟨s x.1.1 x.1.2, x.2, x.1, rfl, rfl⟩⟩ :
        ↥(⋃ k, webStates e s k)) := by
  refine ⟨fun x y hxy => Subtype.ext ?_, fun ⟨p, hp⟩ => ?_⟩
  · have := congrArg Subtype.val hxy
    exact h.2.2.2.2.2.2.1 x.1 y.1 x.2 y.2 (congrArg (fun p => connectedComponentIn _ p.1) this)
      (congrArg Prod.snd this)
  · obtain ⟨k, hb, x, rfl, -⟩ := mem_iUnion.1 hp
    exact ⟨⟨x, hb⟩, rfl⟩

/-- An end on a wall is an end point with its own state only. -/
theorem IsWebParam.mem_webStates_iff {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e)
    {s : Fin nE → Bool → Fin n} {x : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ I.boundary S)
    (k : Fin n) : (endFrame e x).proj ∈ webStates e s k ↔ s x.1 x.2 = k := by
  refine ⟨fun ⟨_, y, hy, hk⟩ => ?_, fun hk => ⟨hx, x, rfl, hk⟩⟩
  rwa [h.2.2.2.2.2.2.1 y x (hy ▸ hx) hx (by rw [hy]) (by rw [hy])] at hk

/-- **An isotopy preserves the height order**: the end points of isotopic webs correspond to each
other, with the same states and, on every wall, in the same order of heights. -/
theorem FramedWeb.Isotopic.exists_equiv_ends [T2Space S] (hn : 2 ≤ n) {W W' : FramedWeb I S n}
    (h : W.Isotopic W') :
    ∃ Φ : ↥(⋃ k, W.states k) ≃ ↥(⋃ k, W'.states k),
      (∀ p k, (Φ p).1 ∈ W'.states k ↔ p.1 ∈ W.states k) ∧
      (∀ p, connectedComponentIn (I.boundary S) (Φ p).1.1 =
        connectedComponentIn (I.boundary S) p.1.1) ∧
      ∀ p q, connectedComponentIn (I.boundary S) p.1.1 =
          connectedComponentIn (I.boundary S) q.1.1 →
        ((Φ p).1.2 < (Φ q).1.2 ↔ p.1.2 < q.1.2) := by
  induction h with
  | rel W W' h =>
    obtain ⟨nC, nE, c, e, s, -, hc, hw, -, -, h0, -, -, h1⟩ := h
    have he : ∀ x, Continuous fun u => (endFrame (e u) x).proj := fun x => by
      have hx : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
      exact continuousOn_univ.1 ((hc x.1).1.continuousOn.comp
        (f := fun u : ℝ => (u, endTime x.2)) (by fun_prop) fun u _ => ⟨trivial, hx⟩)
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hb : ∀ x, (endFrame (e 0) x).proj.1 ∈ I.boundary S ↔
        (endFrame (e 1) x).proj.1 ∈ I.boundary S := fun x =>
      ⟨fun hx => boundary_of_family hn hw he m0 hx m1, fun hx =>
        boundary_of_family hn hw he m1 hx m0⟩
    rw [h0, h1]
    let A := Equiv.ofBijective _ ((hw 0 m0).bijective_ends s)
    let B := Equiv.ofBijective _ ((hw 1 m1).bijective_ends s)
    have hA : ∀ x, (B (Equiv.subtypeEquivRight hb (A.symm (A x)))).1 =
        (endFrame (e 1) x.1).proj := fun x => by rw [A.symm_apply_apply]; rfl
    refine ⟨(A.symm.trans (Equiv.subtypeEquivRight hb)).trans B, fun p k => ?_, fun p => ?_,
      fun p q hpq => ?_⟩
    · obtain ⟨x, rfl⟩ := A.surjective p
      rw [Equiv.trans_apply, Equiv.trans_apply, hA,
        (hw 1 m1).mem_webStates_iff ((hb _).1 x.2)]
      exact ((hw 0 m0).mem_webStates_iff x.2 k).symm
    · obtain ⟨x, rfl⟩ := A.surjective p
      rw [Equiv.trans_apply, Equiv.trans_apply, hA]
      exact connectedComponentIn_of_family hn hw he m1 ((hb _).1 x.2) m0
    · obtain ⟨x, rfl⟩ := A.surjective p
      obtain ⟨y, rfl⟩ := A.surjective q
      simp only [Equiv.trans_apply, hA]
      exact ⟨fun hlt => height_lt_of_family hn hw he m1 ((hb _).1 x.2) ((hb _).1 y.2)
        ((connectedComponentIn_of_family hn hw he m1 ((hb _).1 x.2) m0).trans (hpq.trans
          (connectedComponentIn_of_family hn hw he m0 y.2 m1))) hlt m0,
        fun hlt => height_lt_of_family hn hw he m0 x.2 y.2 hpq hlt m1⟩
  | refl W => exact ⟨.refl _, fun _ _ => .rfl, fun _ => rfl, fun _ _ _ => .rfl⟩
  | symm W W' _ ih =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih
    refine ⟨Φ.symm, fun p k => ?_, fun p => ?_, fun p q hpq => ?_⟩
    · rw [← h1, Φ.apply_symm_apply]
    · rw [← h2, Φ.apply_symm_apply]
    · rw [← h3 _ _ (by rw [← h2, ← h2, Φ.apply_symm_apply, Φ.apply_symm_apply, hpq]),
        Φ.apply_symm_apply, Φ.apply_symm_apply]
  | trans W W₁ W' _ _ ih ih' =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih
    obtain ⟨Ψ, h1', h2', h3'⟩ := ih'
    exact ⟨Φ.trans Ψ, fun p k => (h1' _ k).trans (h1 p k), fun p => (h2' _).trans (h2 p),
      fun p q hpq => (h3' _ _ (by rw [h2, h2, hpq])).trans (h3 p q hpq)⟩

end Skein
