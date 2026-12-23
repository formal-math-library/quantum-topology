import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Pushing an essential loop to a nearby one

Two maps into a set are homotopic there when the segments between their values stay in it; a map
of a finite graph may be chosen with prescribed vertex values and each edge in a prescribed
path-connected set; so a set that projects onto an essential graph along segments is essential.
-/

open Set Topology

namespace Canon

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] {R : Set E}

/-- Maps whose values are joined by segments inside a set are homotopic in it. -/
theorem homotopic_of_segment {X : Type*} [TopologicalSpace X] (f g : C(X, R))
    (h : ∀ x, segment ℝ (f x : E) (g x) ⊆ R) : f.Homotopic g :=
  ⟨{ toFun := fun tx ↦ ⟨(1 - (tx.1 : ℝ)) • (f tx.2 : E) + (tx.1 : ℝ) • (g tx.2 : E), h tx.2
      ⟨1 - (tx.1 : ℝ), tx.1, sub_nonneg.2 tx.1.2.2, tx.1.2.1, sub_add_cancel _ _, rfl⟩⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x ↦ Subtype.ext (by simp)
     map_one_left := fun x ↦ Subtype.ext (by simp) }⟩

/-- A set which is projected along segments in `R` to an essential one, with a map back close to
a right inverse, is essential. -/
theorem IsEssential.of_projection {ρ : C(R, Y)} {S C : Set E} {π G : E → E}
    (hS : IsEssential R ρ S) (hπc : ContinuousOn π C) (hπ : MapsTo π C S) (hGc : ContinuousOn G S)
    (hG : MapsTo G S C) (hnear : ∀ x ∈ S, segment ℝ x (π (G x)) ⊆ S)
    (hseg : ∀ z ∈ C, segment ℝ z (π z) ⊆ R) : IsEssential R ρ C := by
  obtain ⟨hSR, hn⟩ := hS
  have hCR : C ⊆ R := fun z hz ↦ hseg z hz (left_mem_segment ℝ z (π z))
  refine ⟨hCR, fun ⟨y, hy⟩ ↦ hn ⟨y, ?_⟩⟩
  let i : C(S, R) := ⟨inclusion hSR, continuous_inclusion hSR⟩
  let G' : C(S, C) := ⟨fun x ↦ ⟨G x, hG x.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk _⟩
  let j : C(S, R) := ⟨fun x ↦ ⟨π (G x), hSR (hπ (hG x.2))⟩,
    (continuousOn_iff_continuous_domRestrict.1 (hπc.comp hGc hG)).subtype_mk _⟩
  let k : C(S, R) := ⟨fun x ↦ ⟨G x, hCR (hG x.2)⟩,
    (continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk _⟩
  have hij : i.Homotopic j := homotopic_of_segment i j fun x ↦ (hnear x x.2).trans hSR
  have hjk : j.Homotopic k := homotopic_of_segment j k fun x ↦ by
    rw [segment_symm]
    exact hseg _ (hG x.2)
  exact ((ContinuousMap.Homotopic.refl ρ).comp (hij.trans hjk)).trans
    (hy.comp (ContinuousMap.Homotopic.refl G'))

/-- On a finite graph in a complex there is a continuous map with given values at the vertices
which sends each edge into a given set, if the values at its ends are joined there. -/
theorem exists_continuousOn_graph [FiniteDimensional ℝ E] [DecidableEq E]
    {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {B : Finset (Finset E)}
    (hB : ∀ e ∈ B, e ∈ K.faces ∧ e.card = 2) (W : Finset E → Set E) (P : E → E)
    (hW : ∀ e ∈ B, ∀ a ∈ e, ∀ b ∈ e, a ≠ b → JoinedIn (W e) (P a) (P b)) :
    ∃ G : E → E, ContinuousOn G (⋃ e ∈ B, convexHull ℝ (e : Set E)) ∧
      ∀ e ∈ B, MapsTo G (convexHull ℝ (e : Set E)) (W e) := by
  classical
  choose a b hab he using fun e : B ↦ Finset.card_eq_two.1 (hB e e.2).2
  have hmem : ∀ e : B, a e ∈ (e : Finset E) ∧ b e ∈ (e : Finset E) := fun e ↦ by
    rw [he e]
    simp
  choose γ hγ using fun e : B ↦ hW e e.2 _ (hmem e).1 _ (hmem e).2 (hab e)
  let H : B → E → E := fun e x ↦ (γ e).extend (bary K (b e) x)
  let G : E → E := fun x ↦
    if h : ∃ e : B, x ∈ convexHull ℝ ((e : Finset E) : Set E) then H h.choose x else x
  have hvert : ∀ e : B, ∀ v ∈ (e : Finset E), H e v = P v := by
    intro e v hv
    have hvf : ({v} : Finset E) ∈ K.faces :=
      K.down_closed (hB e e.2).1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hb : bary K (b e) v = if b e = v then 1 else 0 := by
      have := bary_eq hvf (w := fun _ ↦ 1) (by simp) (by simp) (b e)
      simpa using this
    change (γ e).extend (bary K (b e) v) = P v
    rw [he e, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hb, if_neg (hab e).symm, Path.extend_zero]
    · rw [hb, if_pos rfl, Path.extend_one]
  have hagree : ∀ e : B, EqOn G (H e) (convexHull ℝ ((e : Finset E) : Set E)) := by
    intro e x hx
    have h : ∃ e : B, x ∈ convexHull ℝ ((e : Finset E) : Set E) := ⟨e, hx⟩
    simp only [G, dif_pos h]
    have hx' := h.choose_spec
    generalize h.choose = e' at hx' ⊢
    by_cases heq : e' = e
    · rw [heq]
    have hi : x ∈ convexHull ℝ (((e' : Finset E) ∩ e : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull (hB _ e'.2).1 (hB e e.2).1 ⟨hx', hx⟩
    have hne : ((e' : Finset E) ∩ e).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hi⟩)
    have hc : ((e' : Finset E) ∩ e).card = 1 := by
      refine le_antisymm (not_lt.1 fun hlt ↦ heq (Subtype.ext ?_)) hne.card_pos
      have h2 := (hB _ e'.2).2
      have h2' := (hB e e.2).2
      have e1 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left (s₁ := (e' : Finset E)) (s₂ := e)) (by omega)
      exact Finset.eq_of_subset_of_card_le (e1 ▸ Finset.inter_subset_right) (by omega)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
    rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hi
    have hv' := Finset.mem_inter.1 (hv.symm ▸ Finset.mem_singleton_self v)
    rw [hi, hvert _ v hv'.1, hvert _ v hv'.2]
  have hHc : ∀ e : B, ContinuousOn (H e) (convexHull ℝ ((e : Finset E) : Set E)) := fun e ↦ by
    refine (γ e).continuous_extend.comp_continuousOn
      (((isPiecewiseAffineOn_vertexMap hK fun y ↦ if y = b e then (1 : ℝ) else 0).1.mono
        (K.convexHull_subset_space (hB e e.2).1)).congr fun x hx ↦ ?_)
    exact bary_eq_vertexMap (b e) (K.convexHull_subset_space (hB e e.2).1 hx)
  refine ⟨G, ?_, fun e hem x hx ↦ ?_⟩
  · have hlf : LocallyFinite fun e : B ↦ convexHull ℝ ((e : Finset E) : Set E) :=
      locallyFinite_of_finite _
    refine (hlf.continuousOn_iUnion (fun e ↦ e.1.finite_toSet.isClosed_convexHull ℝ)
      fun e ↦ (hHc e).congr (hagree e)).mono fun x hx ↦ ?_
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨e, he⟩, hxe⟩
  · rw [hagree ⟨e, hem⟩ hx]
    obtain ⟨hnn, -, h1, -⟩ := bary_spec (hB e hem).1 hx
    have hle : bary K (b ⟨e, hem⟩) x ≤ 1 :=
      h1 ▸ Finset.single_le_sum (fun v _ ↦ hnn v) (hmem ⟨e, hem⟩).2
    change (γ ⟨e, hem⟩).extend _ ∈ W e
    rw [Path.extend_apply _ ⟨hnn _, hle⟩]
    exact hγ ⟨e, hem⟩ _

end Canon
