/-
Path transports over a closed set of isolated points.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.Topology.FinitePuncture

/-!
# Extending path transports over isolated points

A path transport on the complement of a closed set of points with disjoint neighbourhoods that
stay simply connected without the point extends to the whole space.

## Main results

* `PathTransport.exists_comap_compl_eq`: path transports extend over the points.
-/

open Set Topology unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {D : Set X} {V : D → Set X}

namespace PathTransport

variable {G : Type v} [Group G]

/-- A path transport on the complement of a closed set of isolated points, whose neighbourhoods
are simply connected without the point, extends to the whole space. -/
theorem exists_comap_compl_eq (hD : IsClosed D) (hV : ∀ d, IsOpen (V d))
    (hmem : ∀ d : D, ↑d ∈ V d) (hdisj : Pairwise fun d d' => Disjoint (V d) (V d'))
    (hps : ∀ d : D, IsSimplyConnected (V d \ {↑d})) (ρ : PathTransport ↥Dᶜ G) :
    ∃ τ : PathTransport X G,
      τ.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Dᶜ, X)) = ρ := by
  classical
  let P : D → Set ↥Dᶜ := fun d => Subtype.val ⁻¹' V d
  have hP : ∀ d, (Subtype.val : ↥Dᶜ → X) '' P d = V d \ {↑d} := fun d => by
    rw [Subtype.image_preimage_coe]
    ext x
    exact ⟨fun h => ⟨h.2, fun e => h.1 (e ▸ d.2)⟩,
      fun h => ⟨fun hx => h.2 (Set.subtype_eq_of_mem_pairwiseDisjoint hmem hdisj h.1 hx), h.1⟩⟩
  have hex : ∀ d, ∃ u : ↥Dᶜ → G, ρ.IsPotentialOn (P d) u := fun d => by
    have : IsSimplyConnected (P d) := by
      rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, hP d]
      exact hps d
    have : SimplyConnectedSpace (P d) := this
    exact ρ.exists_isPotentialOn (P d)
  choose u hu using hex
  let w : X → G := fun x => if h : x ∈ Dᶜ ∧ ∃ d, x ∈ V d then u h.2.choose ⟨x, h.1⟩ else 1
  have hw : ρ.IsPotentialOn (⋃ d, P d) fun z => w z := by
    refine IsPotentialOn.iUnion (fun d => (hV d).preimage continuous_subtype_val) fun d =>
      (hu d).congr fun z hz => ?_
    have h : z.1 ∈ Dᶜ ∧ ∃ d, z.1 ∈ V d := ⟨z.2, d, hz⟩
    have e : h.2.choose = d := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) h.2.choose_spec hz
    simp only [w, dif_pos h, e]
  let ρ' : PathTransport ↥(⋃ d, V d) G := (trivial _ G).gauge fun z => w z
  obtain ⟨τ, hτ, -⟩ := existsUnique_of_isOpen_union hD.isOpen_compl (isOpen_iUnion hV)
    (eq_univ_of_forall fun x => (em (x ∈ D)).elim
      (fun h => Or.inr (mem_iUnion.2 ⟨⟨x, h⟩, hmem ⟨x, h⟩⟩)) Or.inl) ρ ρ' fun p hp hp' => by
    rw [trivial_gauge_toFun, hw (p.subtypeMk hp) fun s => by
      obtain ⟨d, hd⟩ := mem_iUnion.1 (hp' s)
      exact mem_iUnion.2 ⟨d, hd⟩]
  exact ⟨τ, hτ.1⟩

end PathTransport
