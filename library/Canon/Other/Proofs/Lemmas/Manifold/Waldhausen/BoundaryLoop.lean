import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ReindexedSides
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Topology.Plane.Caratheodory
import Mathlib.Topology.Separation.Connected

/-!
# Isotopies relative to marked points on the boundary

On a triangulated surface with two or more marked points on each boundary circle an isotopy
relative to the marked points moves each boundary edge within itself, so the loop it leaves on the
boundary contracts linearly in the parameters of the edges, and a homeomorphism that fixes the
boundary and is isotopic to the identity is isotopic to it relative to the boundary.

## Main results

* `Canon.IdealTriangulation.isIsotopicToIdRel_boundary`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology unitInterval

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The closed boundary edges lie in the boundary. -/
lemma image_subset_boundary_of_isBoundary {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) :
    (T.edge i).image ⊆ S.boundary := by
  rw [IdealArc.image, ← closure_Ioo (zero_ne_one' ℝ)]
  refine ((T.edge i).continuousOn.mono (closure_Ioo (zero_ne_one' ℝ)).subset).image_closure.trans
    (closure_minimal hi ?_)
  rw [MarkedSurface.boundary, ← manifoldBoundary_eq_boundary]
  exact isClosed_manifoldBoundary

/-- A boundary point that is not marked is on a boundary edge. -/
lemma exists_mem_inner_isBoundary {x : S.carrier} (hx : x ∈ S.boundary) (hm : x ∉ S.marked) :
    ∃ i, (T.edge i).IsBoundary ∧ x ∈ (T.edge i).inner := by
  rcases (T.cover x).resolve_left hm with ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
  · refine ⟨i, (T.edge i).isInterior_or_isBoundary.resolve_left fun h => ?_, hi⟩
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hi) hx
  · exact absurd hx
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (T.face_mem_interior f hz))

/-- A boundary circle. -/
private lemma exists_homeomorph_circle {x : S.carrier} (hx : x ∈ S.boundary) :
    Nonempty (connectedComponentIn S.boundary x ≃ₜ Circle) := by
  have := S.secondCountableTopology_carrier
  have hT : IsTopologicalManifoldWithBoundary 2 S.carrier :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  obtain ⟨-, hcirc⟩ := hT.boundary_circles
  rw [manifoldBoundary_eq_boundary] at hcirc
  obtain ⟨-, ⟨ψ⟩⟩ := hcirc ⟨x, hx⟩
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ψ⟩

/-- The closed boundary edges cover the boundary. -/
lemma exists_mem_image_isBoundary {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ i, (T.edge i).IsBoundary ∧ x ∈ (T.edge i).image := by
  set C := connectedComponentIn S.boundary x
  obtain ⟨ψ⟩ := exists_homeomorph_circle hx
  have hinf : C.Infinite := by
    refine IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn ?_
    rw [← nontrivial_coe_sort]
    have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
      have := congrArg (fun w : Circle => (w : ℂ)) h; norm_num at this⟩
    exact ψ.toEquiv.nontrivial
  set J := {i | (T.edge i).IsBoundary}
  set K := ⋃ i ∈ J, (T.edge i).image
  have hK : IsClosed K := (toFinite J).isClosed_biUnion fun i _ =>
    (isCompact_Icc.image_of_continuousOn (T.edge i).continuousOn).isClosed
  have hin : ∀ y ∈ C, y ∉ S.marked → y ∈ K := fun y hy hm => by
    obtain ⟨i, hi, hyi⟩ := T.exists_mem_inner_isBoundary (connectedComponentIn_subset _ _ hy) hm
    exact mem_biUnion hi (image_mono Ioo_subset_Icc_self hyi)
  obtain ⟨y, hy, hym⟩ := hinf.exists_notMem_finset S.marked
  have hsub : C ⊆ K := by
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K
      ((S.marked : Set S.carrier) \ K) hK (S.marked.finite_toSet.sdiff).isClosed
      (fun z hz => ?_) ?_).resolve_right fun h => hym (h hy).1)
    · by_cases hm : z ∈ S.marked
      · exact (em (z ∈ K)).imp id fun h => ⟨hm, h⟩
      · exact .inl (hin z hz hm)
    · exact eq_empty_iff_forall_notMem.2 fun z hz => hz.2.2.2 hz.2.1
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub (mem_connectedComponentIn hx))
  exact ⟨i, hi, hxi⟩

variable (h2 : ∀ x ∈ S.boundary,
  2 ≤ ((S.marked : Set S.carrier) ∩ connectedComponentIn S.boundary x).ncard)
include T h2

/-- With two marked points on each boundary circle a closed boundary edge is embedded. -/
lemma injOn_Icc_of_isBoundary {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) :
    InjOn (T.edge i) (Icc 0 1) := by
  have hends : T.edge i 0 ≠ T.edge i 1 := by
    intro e
    set v := T.edge i 0 with hv
    have himg := T.image_subset_boundary_of_isBoundary hi
    have hvb : v ∈ S.boundary := himg ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    set C := connectedComponentIn S.boundary v
    have hCi : (T.edge i).image ⊆ C :=
      (isPreconnected_Icc.image _ (T.edge i).continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ himg
    obtain ⟨ψ⟩ := exists_homeomorph_circle hvb
    have hvC : v ∈ C := mem_connectedComponentIn hvb
    -- the circle less the common end is connected, so it is the open edge
    have hpre : IsPreconnected (C \ {v}) := by
      have hc := (isConnected_compl_singleton_circle (ψ ⟨v, hvC⟩)).isPreconnected.image
        (fun z => (ψ.symm z : S.carrier))
        (continuous_subtype_val.comp ψ.symm.continuous).continuousOn
      convert hc using 1
      ext z
      constructor
      · rintro ⟨hz, hne⟩
        exact ⟨ψ ⟨z, hz⟩, fun h => hne (congrArg Subtype.val (ψ.injective h)), by simp⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(ψ.symm w).2, fun h => hw (ψ.symm_apply_eq.1 (Subtype.ext h))⟩
    have hclosed : ∀ j, IsClosed (T.edge j).image := fun j =>
      (isCompact_Icc.image_of_continuousOn (T.edge j).continuousOn).isClosed
    set R := (⋃ j ∈ ({i}ᶜ : Set _), (T.edge j).image) ∪ ((S.marked : Set S.carrier) \ {v})
    have hend : ∀ z ∈ (T.edge i).image, z ≠ v → z ∈ (T.edge i).inner := by
      rintro z ⟨t, ht, rfl⟩ hne
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      exacts [absurd rfl hne, absurd e.symm hne, ⟨t, h, rfl⟩]
    have hnm : ∀ z ∈ (T.edge i).inner, z ∉ S.marked := by
      rintro _ ⟨t, ht, rfl⟩
      exact (T.edge i).notMem_marked t ht
    have hsub : C \ {v} ⊆ (T.edge i).image := by
      obtain ⟨z, hz⟩ := (T.edge i).inner_nonempty
      have hzi : z ∈ (T.edge i).image := image_mono Ioo_subset_Icc_self hz
      have hzC : z ∈ C \ {v} := ⟨hCi hzi, fun h => hnm z hz (h ▸ (T.edge i).zero_mem)⟩
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hpre (T.edge i).image R (hclosed i)
        (((toFinite _).isClosed_biUnion fun j _ => hclosed j).union
          (S.marked.finite_toSet.sdiff).isClosed)
        (fun y hy => ?_) ?_).resolve_right fun h => ?_)
      · by_cases hm : y ∈ S.marked
        · exact .inr (.inr ⟨hm, hy.2⟩)
        obtain ⟨j, -, hyj⟩ :=
          T.exists_mem_inner_isBoundary (connectedComponentIn_subset _ _ hy.1) hm
        rcases eq_or_ne j i with rfl | hj
        · exact .inl (image_mono Ioo_subset_Icc_self hyj)
        · exact .inr (.inl (mem_biUnion hj (image_mono Ioo_subset_Icc_self hyj)))
      · refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyi, hyR⟩ => ?_
        have hin := hend y hyi hy.2
        rcases hyR with hyR | hyR
        · obtain ⟨j, hj, t, ht, rfl⟩ := mem_iUnion₂.1 hyR
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
          · exact hnm _ hin (T.edge j).zero_mem
          · exact hnm _ hin (T.edge j).one_mem
          · exact (T.edge_disjoint hj).notMem_of_mem_left ⟨t, h, rfl⟩ hin
        · exact hnm _ hin hyR.1
      · rcases h hzC with hR | hR
        · obtain ⟨j, hj, t, ht, rfl⟩ := mem_iUnion₂.1 hR
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
          · exact hnm _ hz (T.edge j).zero_mem
          · exact hnm _ hz (T.edge j).one_mem
          · exact (T.edge_disjoint hj).notMem_of_mem_left ⟨t, h', rfl⟩ hz
        · exact hnm _ hz hR.1
    obtain ⟨w, hw, hwv⟩ := exists_ne_of_one_lt_ncard (h2 v hvb) v
    exact hnm w (hend w (hsub ⟨hw.2, hwv⟩) hwv) hw.1
  intro a ha c hc h
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ha with rfl | rfl | ha' <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc'
  exacts [rfl, absurd h hends, absurd (h ▸ (T.edge i).zero_mem) ((T.edge i).notMem_marked _ hc'),
    absurd h.symm hends, rfl, absurd (h ▸ (T.edge i).one_mem) ((T.edge i).notMem_marked _ hc'),
    absurd (h.symm ▸ (T.edge i).zero_mem) ((T.edge i).notMem_marked _ ha'),
    absurd (h.symm ▸ (T.edge i).one_mem) ((T.edge i).notMem_marked _ ha'),
    (T.edge i).injOn ha' hc' h]

/-- An isotopy relative to the marked points moves each boundary edge within itself. -/
private lemma exists_parameterMotion {F : I × S.carrier ≃ₜ I × S.carrier}
    (hF : ∀ q, (F q).1 = q.1) (hF₀ : ∀ x, F (0, x) = (0, x))
    (hFm : ∀ t, ∀ x ∈ S.marked, F (t, x) = (t, x)) (hF₁ : ∀ x ∈ S.boundary, F (1, x) = (1, x))
    {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) :
    ∃ p : I → ℝ → ℝ, ContinuousOn (fun q : I × ℝ => p q.1 q.2) (univ ×ˢ Icc 0 1) ∧
      (∀ t, MapsTo (p t) (Icc 0 1) (Icc 0 1) ∧ p t 0 = 0 ∧ p t 1 = 1 ∧
        StrictMonoOn (p t) (Icc 0 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, p 0 u = u ∧ p 1 u = u) ∧
      ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (F (t, T.edge i u)).2 = T.edge i (p t u) := by
  have hinj := T.injOn_Icc_of_isBoundary h2 hi
  have himg := T.image_subset_boundary_of_isBoundary hi
  have hFi : ∀ t, Injective fun x => (F (t, x)).2 := fun t x y h =>
    (Prod.mk.inj (F.injective (Prod.ext ((hF (t, x)).trans (hF (t, y)).symm) h))).2
  have hFb : ∀ t, ∀ x ∈ S.boundary, (F (t, x)).2 ∈ S.boundary := fun t x hx => by
    let H : S.carrier ≃ₜ S.carrier :=
      { toFun := fun x => (F (t, x)).2
        invFun := fun y => (F.symm (t, y)).2
        left_inv := fun x => by
          show (F.symm (t, (F (t, x)).2)).2 = x
          rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl,
            F.symm_apply_apply]
        right_inv := fun y => by
          have h : (F.symm (t, y)).1 = t := by
            rw [← hF (F.symm (t, y)), F.apply_symm_apply]
          show (F (t, (F.symm (t, y)).2)).2 = y
          rw [show (t, (F.symm (t, y)).2) = F.symm (t, y) from Prod.ext h.symm rfl,
            F.apply_symm_apply] }
    rw [MarkedSurface.boundary, ← manifoldBoundary_eq_boundary] at hx ⊢
    exact (image_manifoldBoundary H).subset (mem_image_of_mem H hx)
  have hkeep : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (F (t, T.edge i u)).2 ∈ (T.edge i).image := by
    intro t u hu
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · exact ⟨0, hu, (congrArg Prod.snd (hFm t _ (T.edge i).zero_mem)).symm⟩
    · exact ⟨1, hu, (congrArg Prod.snd (hFm t _ (T.edge i).one_mem)).symm⟩
    refine image_mono Ioo_subset_Icc_self (mapsTo_inner_of_isPreconnected (i := i)
      (C := range fun s => (F (s, T.edge i u)).2) (isPreconnected_range (by fun_prop))
      (range_subset_iff.2 fun s => hFb s _ (hi ⟨u, hu', rfl⟩))
      (forall_mem_range.2 fun s hm => (T.edge i).notMem_marked u hu' ?_)
      ⟨0, congrArg Prod.snd (hF₀ _)⟩ ⟨u, hu', rfl⟩ ⟨t, rfl⟩)
    have e : (F (s, (F (s, T.edge i u)).2)).2 = (F (s, T.edge i u)).2 := by rw [hFm s _ hm]
    exact hFi s e ▸ hm
  let p : I → ℝ → ℝ := fun t u => invFunOn (T.edge i) (Icc 0 1) (F (t, T.edge i u)).2
  have hp : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1,
      p t u ∈ Icc (0 : ℝ) 1 ∧ T.edge i (p t u) = (F (t, T.edge i u)).2 := fun t u hu =>
    ⟨invFunOn_mem (hkeep t u hu), invFunOn_eq (hkeep t u hu)⟩
  have hpc : ContinuousOn (fun q : I × ℝ => p q.1 q.2) (univ ×ˢ Icc 0 1) := by
    refine (continuousOn_invFunOn isCompact_Icc (T.edge i).continuousOn hinj).comp
      ((continuous_snd.comp F.continuous).comp_continuousOn
        (continuous_fst.continuousOn.prodMk ((T.edge i).continuousOn.comp continuousOn_snd
          fun q hq => hq.2))) fun q hq => hkeep q.1 q.2 hq.2
  have hpe : ∀ t, ∀ u, u = 0 ∨ u = 1 → p t u = u := fun t u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
    have hm : T.edge i u ∈ S.marked := by
      rcases hu with rfl | rfl
      exacts [(T.edge i).zero_mem, (T.edge i).one_mem]
    exact hinj (hp t u hu').1 hu' ((hp t u hu').2.trans (congrArg Prod.snd (hFm t _ hm)))
  refine ⟨p, hpc, fun t => ⟨fun u hu => (hp t u hu).1, hpe t 0 (.inl rfl), hpe t 1 (.inr rfl), ?_⟩,
    fun u hu => ⟨?_, ?_⟩, fun t u hu => (hp t u hu).2.symm⟩
  · refine (hpc.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu => ⟨trivial, hu⟩).strictMonoOn_of_injOn_Icc zero_le_one ?_ fun a ha b hb h => ?_
    · rw [hpe t 0 (.inl rfl), hpe t 1 (.inr rfl)]
      exact zero_le_one
    · exact hinj ha hb (hFi t ((hp t a ha).2.symm.trans (h ▸ (hp t b hb).2)))
  · exact hinj (hp 0 u hu).1 hu ((hp 0 u hu).2.trans (congrArg Prod.snd (hF₀ _)))
  · exact hinj (hp 1 u hu).1 hu
      ((hp 1 u hu).2.trans (congrArg Prod.snd (hF₁ _ (himg ⟨u, hu, rfl⟩))))

/-- **Absorbing the boundary**: a homeomorphism that fixes the boundary and is isotopic to the
identity relative to the marked points is isotopic to it relative to the boundary. -/
theorem isIsotopicToIdRel_boundary {f : S.carrier ≃ₜ S.carrier}
    (hf : MarkedSurface.IsIsotopicToId f) (hfix : ∀ x ∈ S.boundary, f x = x) :
    IsIsotopicToIdRel S.boundary f := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hf
  choose p hpc hp hp01 hpF using fun i : {i // (T.edge i).IsBoundary} =>
    T.exists_parameterMotion h2 hF hF₀ hFm (fun x hx => by rw [hF₁, hfix x hx]) i.2
  choose j u hu hju using fun x : S.boundary =>
    let ⟨i, hi, t, ht, e⟩ := T.exists_mem_image_isBoundary x.2
    (⟨⟨i, hi⟩, t, ht, e⟩ : ∃ i : {i // (T.edge i).IsBoundary}, ∃ t ∈ Icc (0 : ℝ) 1,
      T.edge i t = x)
  -- the parameter moves linearly back
  let m : {i // (T.edge i).IsBoundary} → I → I → ℝ → ℝ := fun i t s v =>
    (1 - (s : ℝ)) * p i t v + s * v
  have hm : ∀ i t s, MapsTo (m i t s) (Icc 0 1) (Icc 0 1) := fun i t s v hv =>
    convex_Icc (0 : ℝ) 1 ((hp i t).1 hv) hv (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  have hm0 : ∀ i t s, m i t s 0 = 0 := fun i t s => by simp [m, (hp i t).2.1]
  have hm1 : ∀ i t s, m i t s 1 = 1 := fun i t s => by simp [m, (hp i t).2.2.1]
  have hend : ∀ i t s, ∀ v ∈ Icc (0 : ℝ) 1, T.edge i.1 v ∈ S.marked → m i t s v = v := by
    intro i t s v hv hmk
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | h
    exacts [hm0 i t s, hm1 i t s, absurd hmk ((T.edge i.1).notMem_marked v h)]
  let G₀ : I → I → S.boundary → S.carrier := fun t s x => T.edge (j x).1 (m (j x) t s (u x))
  have hG : ∀ t s i (v : ℝ) (x : S.boundary), v ∈ Icc (0 : ℝ) 1 → T.edge i.1 v = x →
      G₀ t s x = T.edge i.1 (m i t s v) := by
    intro t s i v x hv e
    by_cases hmk : (x : S.carrier) ∈ S.marked
    · show T.edge (j x).1 _ = _
      rw [hend _ t s _ (hu x) (by rw [hju]; exact hmk), hend i t s v hv (by rw [e]; exact hmk),
        hju, e]
    have hin : ∀ {i : {i // (T.edge i).IsBoundary}} {v}, v ∈ Icc (0 : ℝ) 1 → T.edge i.1 v = x →
        (x : S.carrier) ∈ (T.edge i.1).inner := fun {i v} hv e => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | h
      exacts [absurd (e ▸ (T.edge i.1).zero_mem) hmk, absurd (e ▸ (T.edge i.1).one_mem) hmk,
        ⟨v, h, e⟩]
    obtain rfl : j x = i := Subtype.ext <| by_contra fun hne =>
      (T.edge_disjoint hne).notMem_of_mem_left (hin (hu x) (hju x)) (hin hv e)
    rw [T.injOn_Icc_of_isBoundary h2 (j x).2 hv (hu x) (e.trans (hju x).symm)]
  let G : I → I → S.boundary → S.boundary := fun t s x => ⟨G₀ t s x,
    T.image_subset_boundary_of_isBoundary (j x).2 ⟨_, hm _ t s (hu x), rfl⟩⟩
  have hGc : Continuous fun q : I × I × S.boundary => G q.1 q.2.1 q.2.2 := by
    refine Continuous.subtype_mk ?_ _
    let D : {i // (T.edge i).IsBoundary} → Set (I × I × S.boundary) := fun i =>
      {q | (q.2.2 : S.carrier) ∈ (T.edge i.1).image}
    have hD : ⋃ i, D i = univ := eq_univ_of_forall fun q =>
      mem_iUnion.2 ⟨j q.2.2, u q.2.2, hu _, hju _⟩
    rw [← continuousOn_univ, ← hD]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun i =>
      (isCompact_Icc.image_of_continuousOn (T.edge i.1).continuousOn).isClosed.preimage
        (by fun_prop)) fun i => ?_
    let v : I × I × S.boundary → ℝ := fun q => invFunOn (T.edge i.1) (Icc 0 1) q.2.2
    have hv : ∀ q ∈ D i, v q ∈ Icc (0 : ℝ) 1 ∧ T.edge i.1 (v q) = q.2.2 := fun q hq =>
      ⟨invFunOn_mem hq, invFunOn_eq hq⟩
    have hvc : ContinuousOn v (D i) :=
      (continuousOn_invFunOn isCompact_Icc (T.edge i.1).continuousOn
        (T.injOn_Icc_of_isBoundary h2 i.2)).comp (by fun_prop) fun q hq => hq
    refine ((T.edge i.1).continuousOn.comp (f := fun q : I × I × S.boundary =>
      m i q.1 q.2.1 (v q)) ?_ fun q hq => hm i _ _ (hv q hq).1).congr
        fun q hq => hG _ _ i (v q) q.2.2 (hv q hq).1 (hv q hq).2
    exact (((continuous_const.sub (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).continuousOn).mul ((hpc i).comp
        (continuous_fst.continuousOn.prodMk hvc) fun q hq => ⟨trivial, (hv q hq).1⟩)).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousOn.mul hvc)
  have hmc : ∀ i t s, ContinuousOn (m i t s) (Icc 0 1) := fun i t s =>
    (continuousOn_const.mul ((hpc i).comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv => ⟨trivial, hv⟩)).add (continuousOn_const.mul continuousOn_id)
  have hmi : ∀ i t s, InjOn (m i t s) (Icc 0 1) := fun i t s => StrictMonoOn.injOn <| by
    intro a ha b hb hab
    have hpab := (hp i t).2.2.2 ha hb hab
    rcases s.2.1.eq_or_lt with h | h
    · simp only [m, ← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hpab
    · nlinarith [mul_pos h (sub_pos.2 hab),
        mul_nonneg (sub_nonneg.2 s.2.2) (sub_pos.2 hpab).le]
  have hGb : ∀ t s, Bijective (G t s) := fun t s => by
    refine ⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩
    · have e' : T.edge (j x).1 (m (j x) t s (u x)) = T.edge (j y).1 (m (j y) t s (u y)) :=
        congrArg Subtype.val e
      have hcase : ∀ z, T.edge (j z).1 (m (j z) t s (u z)) ∈ S.marked →
          (z : S.carrier) = T.edge (j z).1 (m (j z) t s (u z)) := fun z hz => by
        have hfix : u z = m (j z) t s (u z) := by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm _ t s (hu z)) with h | h | h
          · rw [h]; exact hmi _ t s (hu z) (left_mem_Icc.2 zero_le_one) (h.trans (hm0 _ t s).symm)
          · rw [h]; exact hmi _ t s (hu z) (right_mem_Icc.2 zero_le_one) (h.trans (hm1 _ t s).symm)
          · exact absurd hz ((T.edge _).notMem_marked _ h)
        rw [← hfix, hju]
      by_cases hz : T.edge (j x).1 (m (j x) t s (u x)) ∈ S.marked
      · rw [hcase x hz, hcase y (e' ▸ hz), e']
      have hin : ∀ z, T.edge (j z).1 (m (j z) t s (u z)) ∉ S.marked →
          m (j z) t s (u z) ∈ Ioo (0 : ℝ) 1 := fun z hz => by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm _ t s (hu z)) with h | h | h
        exacts [absurd (h ▸ (T.edge _).zero_mem) hz, absurd (h ▸ (T.edge _).one_mem) hz, h]
      have hj : j x = j y := Subtype.ext <| by_contra fun hne =>
        (T.edge_disjoint hne).notMem_of_mem_left ⟨_, hin x hz, rfl⟩
          ⟨_, hin y (e' ▸ hz), e'.symm⟩
      have key : ∀ i, i = j y → ∀ a ∈ Icc (0 : ℝ) 1,
          T.edge i.1 (m i t s a) = T.edge (j y).1 (m (j y) t s (u y)) → T.edge i.1 a = y := by
        rintro i rfl a ha e''
        rw [hmi _ t s ha (hu y) (T.injOn_Icc_of_isBoundary h2 (j y).2 (hm _ t s ha)
          (hm _ t s (hu y)) e''), hju]
      exact (hju x).symm.trans (key _ hj _ (hu x) e')
    · obtain ⟨v, hv, hvy⟩ := (intermediate_value_Icc zero_le_one (hmc (j y) t s))
        (show u y ∈ Icc (m (j y) t s 0) (m (j y) t s 1) by rw [hm0, hm1]; exact hu y)
      refine ⟨⟨_, T.image_subset_boundary_of_isBoundary (j y).2 ⟨v, hv, rfl⟩⟩, Subtype.ext ?_⟩
      show G₀ t s _ = _
      rw [hG t s (j y) v _ hv rfl, hvy, hju]
  have := S.secondCountableTopology_carrier
  have hT : IsTopologicalManifoldWithBoundary 2 S.carrier :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  obtain ⟨c, hc, hc0, -⟩ := hT.exists_boundaryCollar
  have hbd : manifoldBoundary 2 S.carrier = S.boundary := manifoldBoundary_eq_boundary
  revert c
  rw [hbd]
  intro c hc hc0
  refine isIsotopicToIdRel_of_loop (hbd ▸ isClosed_manifoldBoundary) hc hc0 F hF hF₀ hF₁ G hGc
    (fun t r => hGb t r) (fun t x => ?_) (fun t x => ?_) (fun r x => ?_) fun r x => ?_
  · show _ = G₀ t 0 x
    rw [show G₀ t 0 x = T.edge (j x).1 (p (j x) t (u x)) from by simp [G₀, m],
      ← hpF (j x) t (u x) (hu x), hju]
  all_goals refine Subtype.ext ?_
  · show G₀ t 1 x = x
    simp [G₀, m, hju]
  · show G₀ 0 r x = x
    simp only [G₀, m, (hp01 (j x) _ (hu x)).1, ← add_mul, sub_add_cancel, one_mul, hju]
  · show G₀ 1 r x = x
    simp only [G₀, m, (hp01 (j x) _ (hu x)).2, ← add_mul, sub_add_cancel, one_mul, hju]

end Canon.IdealTriangulation

end
