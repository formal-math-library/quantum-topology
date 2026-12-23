/-
Superlevel sets without critical values keep their components.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact

/-!
# The mountain pass principle

For a continuous function `f` on a compact locally connected Hausdorff space:

* `Riemannian.KappaSolutions.subset_iUnion_component`: the component of a point in `{s < f}` is
  exhausted by its components in the higher superlevel sets.
* `Riemannian.KappaSolutions.eq_of_maximum`: if `{a < f}` is preconnected, the maximum value is
  taken at finitely many points only, and near every point of a level between `a` and the maximum
  the part above the level is connected and not empty, then the maximum is taken only once.
-/

open Set Filter
open scoped Topology

namespace Riemannian.KappaSolutions

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {f : X → ℝ}

/-- The component of `p` in `{s < f}` is exhausted by its components in `{r < f}`, `s < r`. -/
theorem subset_iUnion_component (hf : Continuous f) {s : ℝ} {p : X} (hp : s < f p) {S : Set X}
    (hS : IsPreconnected S) (hpS : p ∈ S) (hSs : S ⊆ {x | s < f x}) :
    S ⊆ ⋃ r ∈ Ioo s (f p), connectedComponentIn {x | r < f x} p := by
  set U := ⋃ r ∈ Ioo s (f p), connectedComponentIn {x | r < f x} p
  have ho : ∀ r, IsOpen {x | r < f x} := fun r => isOpen_lt continuous_const hf
  have hU : IsOpen U := isOpen_biUnion fun r _ => (ho r).connectedComponentIn
  intro z hz
  by_contra hzU
  -- the points of `S` outside `U` form an open set of `S`
  have hopen : ∀ w ∈ S, w ∉ U → ∃ V ∈ 𝓝 w, Disjoint V U := by
    intro w hw hwU
    obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (hSs hw) hp)
    have hrw : r < f w := lt_of_lt_of_le hr' (min_le_left _ _)
    have hrp : r < f p := lt_of_lt_of_le hr' (min_le_right _ _)
    refine ⟨connectedComponentIn {x | r < f x} w,
      (ho r).connectedComponentIn.mem_nhds (mem_connectedComponentIn hrw),
      Set.disjoint_left.2 fun v hv hvU => hwU ?_⟩
    obtain ⟨r', hr₁, hv'⟩ := mem_iUnion₂.1 hvU
    have hle : r ⊓ r' ∈ Ioo s (f p) := ⟨lt_min hr hr₁.1, lt_of_le_of_lt (min_le_left _ _) hrp⟩
    refine mem_iUnion₂.2 ⟨r ⊓ r', hle, ?_⟩
    have h1 := connectedComponentIn_mono w (F := {x | r < f x}) (G := {x | r ⊓ r' < f x})
      (fun x (hx : r < f x) => lt_of_le_of_lt (min_le_left r r') hx) hv
    have h2 := connectedComponentIn_mono p (F := {x | r' < f x}) (G := {x | r ⊓ r' < f x})
      (fun x (hx : r' < f x) => lt_of_le_of_lt (min_le_right r r') hx) hv'
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn (F := {x | r ⊓ r' < f x}) (lt_of_le_of_lt (min_le_left _ _) hrw)
  choose! V hV hVU using hopen
  set W := ⋃ w ∈ S \ U, interior (V w)
  obtain ⟨m, hm, hm'⟩ := exists_between hp
  have hpU : p ∈ U := mem_iUnion₂.2 ⟨m, ⟨hm, hm'⟩, mem_connectedComponentIn hm'⟩
  obtain ⟨x, -, hxU, hxW⟩ := hS U W hU (isOpen_biUnion fun _ _ => isOpen_interior)
    (fun w hw => by
      by_cases hwU : w ∈ U
      · exact Or.inl hwU
      · exact Or.inr (mem_iUnion₂.2 ⟨w, ⟨hw, hwU⟩, mem_interior_iff_mem_nhds.2 (hV w hw hwU)⟩))
    ⟨p, hpS, hpU⟩ ⟨z, hz, mem_iUnion₂.2 ⟨z, ⟨hz, hzU⟩, mem_interior_iff_mem_nhds.2 (hV z hz hzU)⟩⟩
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hxW
  exact Set.disjoint_left.1 (hVU w hw.1 hw.2) (interior_subset hxw) hxU

variable [CompactSpace X] [T2Space X] {a b : ℝ}

/-- **Mountain pass.** If `{a < f}` is preconnected, `f ≤ b` takes the value `b` at finitely many
points only, and near each point of a level between `a` and `b` the part above the level is
connected and not empty, then `f` takes the value `b` only once. -/
theorem eq_of_maximum (hf : Continuous f) (hab : a < b) (hb : ∀ x, f x ≤ b)
    (hfin : {x | f x = b}.Finite) (hconn : IsPreconnected {x | a < f x})
    (hreg : ∀ z, f z ∈ Ioo a b → ∀ W ∈ 𝓝 z, ∃ N ∈ 𝓝 z, N ⊆ W ∧
      IsPreconnected (N ∩ {x | f z < f x}) ∧ (N ∩ {x | f z < f x}).Nonempty)
    {p q : X} (hp : f p = b) (hq : f q = b) : p = q := by
  by_contra hpq
  set C : ℝ → Set X := fun s => connectedComponentIn {x | s < f x} p
  have ho : ∀ r, IsOpen {x | r < f x} := fun r => isOpen_lt continuous_const hf
  have hp' : ∀ {s}, s < b → s < f p := fun h => hp.symm ▸ h
  have hcompact : ∀ {O : Set X}, IsOpen O → ∀ {s}, {x | s ≤ f x} ⊆ O →
      ∀ᶠ r in 𝓝[<] s, {x | r < f x} ⊆ O := by
    intro O hO s hsub
    rcases (Oᶜ : Set X).eq_empty_or_nonempty with h | h
    · exact Eventually.of_forall fun r x _ => by_contra fun hx => h.subset hx
    obtain ⟨x₀, hx₀, hmax⟩ := hO.isClosed_compl.isCompact.exists_isMaxOn h hf.continuousOn
    have hlt : f x₀ < s := not_le.1 fun hle => hx₀ (hsub hle)
    filter_upwards [Ioo_mem_nhdsLT hlt] with r hr x hx
    by_contra hxO
    exact (hmax hxO).not_gt (hr.1.trans hx)
  set G : Set ℝ := {s | a < s ∧ s < b ∧ q ∈ C s}
  -- the component at a higher level keeps the point `q`
  have hup : ∀ s, s < b → ∀ S : Set X, IsPreconnected S → p ∈ S → S ⊆ {x | s < f x} → q ∈ S →
      ∃ r, s < r ∧ r < b ∧ q ∈ C r := by
    intro s hs S hS hpS hSs hqS
    obtain ⟨r, hr, hqr⟩ := mem_iUnion₂.1 (subset_iUnion_component hf (hp' hs) hS hpS hSs hqS)
    exact ⟨r, hr.1, hp ▸ hr.2, hqr⟩
  have hne : G.Nonempty := by
    obtain ⟨r, h1, h2, h3⟩ := hup a hab _ hconn (hp' hab) subset_rfl (show a < f q from hq.symm ▸ hab)
    exact ⟨r, h1, h2, h3⟩
  -- near the maximum `p` and `q` are separated
  obtain ⟨b', hb', hsep⟩ : ∃ b', b' < b ∧ ∀ s, b' < s → s < b → q ∉ C s := by
    obtain ⟨U, V, hU, hV, hpU, hV', hUV⟩ : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
        {x | f x = b} \ {p} ⊆ V ∧ Disjoint U V := by
      obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
        (s := {p}) (t := {x | f x = b} \ {p}) isCompact_singleton (hfin.subset sdiff_subset).isCompact
        (disjoint_sdiff_right)
      exact ⟨U, V, hU, hV, h1 rfl, h2, h3⟩
    have hcov : {x | b ≤ f x} ⊆ U ∪ V := fun x hx => by
      rcases eq_or_ne x p with rfl | hxp
      · exact Or.inl hpU
      · exact Or.inr (hV' ⟨le_antisymm (hb x) hx, hxp⟩)
    obtain ⟨b', hb', hball⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hcompact (hU.union hV) hcov)
    refine ⟨b', hb', fun s hs hs' hqs => ?_⟩
    have hsub : C s ⊆ U ∪ V := (connectedComponentIn_subset _ _).trans (hball ⟨hs, hs'⟩)
    obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_connectedComponentIn U V hU hV hsub
      ⟨p, mem_connectedComponentIn (hp' hs'), hpU⟩ ⟨q, hqs, hV' ⟨hq, Ne.symm hpq⟩⟩
    exact Set.disjoint_left.1 hUV hxU hxV
  have hbdd : BddAbove G := ⟨b, fun s hs => hs.2.1.le⟩
  set s₁ := sSup G
  have hs₁le : s₁ ≤ max a b' := csSup_le hne fun s hs => by
    by_contra h
    exact hsep s (lt_of_le_of_lt (le_max_right _ _) (not_le.1 h)) hs.2.1 hs.2.2
  have hs₁b : s₁ < b := hs₁le.trans_lt (max_lt hab hb')
  have hs₁a : a < s₁ := hne.some_mem.1.trans_le (le_csSup hbdd hne.some_mem)
  have hbelow : ∀ s, s < s₁ → q ∈ C s := by
    intro s hs
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup hne hs
    exact connectedComponentIn_mono p (fun x hx => lt_trans hsr hx) hr.2.2
  have hnot : q ∉ C s₁ := fun h => by
    obtain ⟨r, h1, h2, h3⟩ := hup s₁ hs₁b _ isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hp' hs₁b)) (connectedComponentIn_subset _ _) h
    exact (le_csSup hbdd (show r ∈ G from ⟨hs₁a.trans h1, h2, h3⟩)).not_gt h1
  -- the closure of the component at the level `s₁` is a piece of `{s₁ ≤ f}`
  set K : Set X := {x | s₁ ≤ f x}
  set D : Set X := closure (C s₁)
  have hDK : D ⊆ K := closure_minimal (fun x hx =>
    show s₁ ≤ f x from (connectedComponentIn_subset {x | s₁ < f x} p hx : s₁ < f x).le)
    (isClosed_le continuous_const hf)
  have hupper : ∀ x, s₁ < f x → x ∈ D → x ∈ C s₁ := by
    intro x hx hxD
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hxD _
      ((ho s₁).connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))
    show x ∈ connectedComponentIn {x | s₁ < f x} p
    rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hx
  have hlevel : ∀ w, f w = s₁ → ∀ W ∈ 𝓝 w, ∃ v ∈ W, s₁ < f v := fun w hw W hW => by
    obtain ⟨N, -, hNW, -, ⟨v, hvN, hv⟩⟩ := hreg w (by rw [hw]; exact ⟨hs₁a, hs₁b⟩) W hW
    exact ⟨v, hNW hvN, hw ▸ hv⟩
  have hrel : ∀ x ∈ D, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ K ⊆ D := by
    intro x hxD
    rcases (show s₁ ≤ f x from hDK hxD).eq_or_lt with hfx | hfx
    · obtain ⟨N, hN, -, hNc, -⟩ := hreg x (by rw [← hfx]; exact ⟨hs₁a, hs₁b⟩) univ univ_mem
      rw [← hfx] at hNc
      obtain ⟨v, hvN, hvC⟩ := mem_closure_iff_nhds.1 hxD _ hN
      have hvs : s₁ < f v := connectedComponentIn_subset {x | s₁ < f x} p hvC
      have hsub : N ∩ {x | s₁ < f x} ⊆ C s₁ := fun u hu => by
        show u ∈ connectedComponentIn {x | s₁ < f x} p
        rw [connectedComponentIn_eq hvC]
        exact hNc.subset_connectedComponentIn (x := v) ⟨hvN, hvs⟩ inter_subset_right hu
      refine ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, fun u hu => ?_⟩
      rcases (show s₁ ≤ f u from hu.2).eq_or_lt with h | h
      · refine mem_closure_iff_nhds.2 fun W hW => ?_
        obtain ⟨v', hv', hv''⟩ := hlevel u h.symm (W ∩ interior N)
          (inter_mem hW (isOpen_interior.mem_nhds hu.1))
        exact ⟨v', hv'.1, hsub ⟨interior_subset hv'.2, hv''⟩⟩
      · exact subset_closure (hsub ⟨interior_subset hu.1, h⟩)
    · exact ⟨C s₁, (ho s₁).connectedComponentIn, hupper x hfx hxD,
        inter_subset_left.trans subset_closure⟩
  choose! O hOo hxO hOK using hrel
  set E := K \ ⋃ x ∈ D, O x
  have hE : IsCompact E :=
    ((isClosed_le continuous_const hf).sdiff (isOpen_biUnion hOo)).isCompact
  obtain ⟨U, V, hU, hV, hDU, hEV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isClosed_closure.isCompact : IsCompact D) hE
    (Set.disjoint_left.2 fun x hx hxE => hxE.2 (mem_iUnion₂.2 ⟨x, hx, hxO x hx⟩))
  have hcov : K ⊆ U ∪ V := fun x hx => by
    by_cases h : x ∈ ⋃ y ∈ D, O y
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h
      exact Or.inl (hDU (hOK y hy ⟨hxy, hx⟩))
    · exact Or.inr (hEV ⟨hx, h⟩)
  obtain ⟨s, hsub, -, hs⟩ := ((hcompact (hU.union hV) hcov).and
    (Ioo_mem_nhdsLT hs₁a)).exists
  have hpU : p ∈ U := hDU (subset_closure (mem_connectedComponentIn (hp' hs₁b)))
  have hqV : q ∈ V := by
    refine hEV ⟨show s₁ ≤ f q from hq.symm ▸ hs₁b.le, fun h => hnot ?_⟩
    obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 h
    exact hupper q (hq.symm ▸ hs₁b) (hOK y hy ⟨hqy, show s₁ ≤ f q from hq.symm ▸ hs₁b.le⟩)
  obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_connectedComponentIn U V hU hV
    ((connectedComponentIn_subset _ _).trans hsub)
    ⟨p, mem_connectedComponentIn (hp' (hs.trans hs₁b)), hpU⟩ ⟨q, hbelow s hs, hqV⟩
  exact Set.disjoint_left.1 hUV hxU hxV

end Riemannian.KappaSolutions
