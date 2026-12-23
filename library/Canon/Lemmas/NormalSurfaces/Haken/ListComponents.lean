/-
The components of a list of tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.BoundedSearch
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.Triangulation.Realization
import Canon.Manifold3.SphereRecognition
import Mathlib.Topology.Connected.Clopen

/-!
# Components of lists of tetrahedra

Two members of a list are joined when they have a label in common.  The members joined to one make
a list with the same bound on the labels, and its space is the connected component of that member
in the space of the whole list.

## Main definitions and results

* `NormalSurfaces.Haken.componentList`, `componentsList`.
* `NormalSurfaces.Haken.computable_componentsList`.
* `NormalSurfaces.Haken.isConnected_componentList`,
  `NormalSurfaces.Haken.connectedComponentIn_eq`.
* `NormalSurfaces.Haken.exists_mem_componentsList`: every point lies in a listed component.
-/

open Set AbstractSimplicialComplex Manifold3

namespace NormalSurfaces.Haken

/-- Whether two lists have a label in common. -/
def sharesLabel (l m : List ℕ) : Bool := l.any fun v => m.any fun w => decide (v = w)

/-- Two lists share a label when some label is in both. -/
theorem sharesLabel_iff {l m : List ℕ} : sharesLabel l m = true ↔ ∃ v ∈ l, v ∈ m := by
  simp [sharesLabel]

/-- The members joined to a given one. -/
abbrev componentList (d : ℕ × List (List ℕ)) (l : List ℕ) : ℕ × List (List ℕ) :=
  (d.1, Conjugacy.reached d.2 sharesLabel l)

/-- The components of all members. -/
def componentsList (d : ℕ × List (List ℕ)) : List (ℕ × List (List ℕ)) :=
  d.2.map (componentList d)

/-- Sharing a label is primitive recursive. -/
theorem primrec_sharesLabel : Primrec₂ sharesLabel := by
  have hp : Primrec fun r : ((List ℕ × List ℕ) × ℕ) × ℕ => decide (r.1.2 = r.2) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact primrec_list_any Primrec.fst
    (primrec_list_any (Primrec.snd.comp Primrec.fst) hp.to₂).to₂

/-- A component is computable from the list and a member. -/
theorem computable_componentList : Computable₂ componentList := by
  have he : Computable fun q : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ × List ℕ =>
      sharesLabel q.2.1 q.2.2 :=
    primrec_sharesLabel.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hr : Computable fun q : (ℕ × List (List ℕ)) × List ℕ =>
      Conjugacy.reached q.1.2 sharesLabel q.2 :=
    Conjugacy.computable_reached (e := fun _ => sharesLabel)
      (Computable.snd.comp Computable.fst) Computable.snd he
  exact ((Computable.fst.comp Computable.fst).pair hr).to₂

/-- The components are computable. -/
theorem computable_componentsList : Computable componentsList :=
  Conjugacy.computable_map Computable.snd computable_componentList

variable {d : ℕ × List (List ℕ)} {l : List ℕ}

/-- The members of a component are members, joined to the first. -/
theorem mem_componentList_iff (hl : l ∈ d.2) {m : List ℕ} :
    m ∈ (componentList d l).2 ↔
      Relation.ReflTransGen (fun u v => v ∈ d.2 ∧ sharesLabel u v = true) l m :=
  Conjugacy.mem_reached_iff hl

/-- The members of a component are members. -/
theorem mem_of_mem_componentList (hl : l ∈ d.2) {m : List ℕ} (hm : m ∈ (componentList d l).2) :
    m ∈ d.2 := by
  rcases (mem_componentList_iff hl).1 hm with _ | ⟨-, h⟩
  exacts [hl, h.1]

/-- A component of a list of tetrahedra is one. -/
theorem isTetrahedronList_componentList (hd : IsTetrahedronList d) (hl : l ∈ d.2) :
    IsTetrahedronList (componentList d l) :=
  fun m hm => hd m (mem_of_mem_componentList hl hm)

/-- The labels of a member. -/
def memberFace (d : ℕ × List (List ℕ)) (m : List ℕ) : Finset (Fin (d.1 + 1)) :=
  Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ m

/-- The space of a list is the union of the closed faces of its members. -/
theorem mem_tetrahedraSpace_iff {x : Fin (d.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace d ↔ ∃ m ∈ d.2, x ∈ closedFace (memberFace d m) := by
  simp [tetrahedraSpace, memberFace]

/-- The space of a component is the union of its faces. -/
theorem mem_componentList_space_iff {x : Fin (d.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace (componentList d l) ↔
      ∃ m ∈ (componentList d l).2, x ∈ closedFace (memberFace d m) :=
  mem_tetrahedraSpace_iff (d := componentList d l)

/-- The space of a component lies in the space of the list. -/
theorem tetrahedraSpace_componentList_subset (hl : l ∈ d.2) :
    (tetrahedraSpace (componentList d l) : Set (Fin (d.1 + 1) → ℝ)) ⊆ tetrahedraSpace d := by
  intro x hx
  obtain ⟨m, hm, h⟩ := mem_componentList_space_iff.1 hx
  exact mem_tetrahedraSpace_iff.2 ⟨m, mem_of_mem_componentList hl hm, h⟩

/-- A member whose face meets the space of a component belongs to it. -/
theorem mem_componentList_of_mem_closedFace (hl : l ∈ d.2) {m : List ℕ} (hm : m ∈ d.2)
    {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace (componentList d l))
    (hxm : x ∈ closedFace (memberFace d m)) : m ∈ (componentList d l).2 := by
  obtain ⟨k, hk, hxk⟩ := mem_componentList_space_iff.1 hx
  refine (mem_componentList_iff hl).2 (((mem_componentList_iff hl).1 hk).tail ⟨hm, ?_⟩)
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! h
    simpa [h] using hxm.1.2
  refine sharesLabel_iff.2 ⟨v, ?_, ?_⟩ <;> by_contra h
  · exact hv (hxk.2 v (by simp [memberFace, h]))
  · exact hv (hxm.2 v (by simp [memberFace, h]))

/-- The space of a component is closed. -/
theorem isClosed_componentList_space :
    IsClosed (tetrahedraSpace (componentList d l) : Set (Fin (d.1 + 1) → ℝ)) :=
  (componentList d l).2.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedFace _

/-- The space of a component is open and closed in the space of the list. -/
theorem isClopen_componentList_space (hl : l ∈ d.2) :
    IsClopen ((↑) ⁻¹' tetrahedraSpace (componentList d l) : Set (tetrahedraSpace d)) := by
  classical
  refine ⟨isClosed_componentList_space.preimage continuous_subtype_val, ?_⟩
  set U := ⋃ m ∈ {m | m ∈ d.2 ∧ m ∉ (componentList d l).2}, closedFace (memberFace d m)
  have hU : IsClosed U := (d.2.finite_toSet.subset fun _ h => h.1).isClosed_biUnion
    fun _ _ => isClosed_closedFace _
  rw [show ((↑) ⁻¹' tetrahedraSpace (componentList d l) : Set (tetrahedraSpace d)) =
    (((↑) : tetrahedraSpace d → _) ⁻¹' U)ᶜ by
    ext x
    simp only [U, mem_preimage, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    refine ⟨fun hx m hm hxm => hm.2 (mem_componentList_of_mem_closedFace hl hm.1 hx hxm),
      fun h => ?_⟩
    obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace_iff.1 x.2
    exact mem_componentList_space_iff.2
      ⟨m, not_not.1 fun hnot => h m ⟨hm, hnot⟩ hxm, hxm⟩]
  exact (hU.preimage continuous_subtype_val).isOpen_compl

/-- The members of a list of tetrahedra are nonempty with labels within the bound. -/
theorem ne_nil_and_le_of_isTetrahedronList (hd : IsTetrahedronList d) :
    ∀ m ∈ d.2, m ≠ [] ∧ ∀ v ∈ m, v ≤ d.1 :=
  fun m hm => ⟨fun h => by simpa [h] using (hd m hm).1, fun v hv => ((hd m hm).2.2 v hv).2⟩

/-- A member with a label within the bound has a point. -/
theorem nonempty_closedFace (hd : ∀ m ∈ d.2, m ≠ [] ∧ ∀ v ∈ m, v ≤ d.1) {m : List ℕ}
    (hm : m ∈ d.2) : (closedFace (memberFace d m)).Nonempty := by
  obtain ⟨a, k, rfl⟩ := List.exists_cons_of_ne_nil (hd m hm).1
  refine ⟨Pi.single ⟨a, Nat.lt_succ_of_le ((hd _ hm).2 a List.mem_cons_self)⟩ 1,
    single_mem_stdSimplex ℝ _, fun v hv => Pi.single_eq_of_ne (fun h => hv ?_) _⟩
  subst h
  simp [memberFace]

/-- **The space of a component is connected.** -/
theorem isConnected_componentList (hd : ∀ m ∈ d.2, m ≠ [] ∧ ∀ v ∈ m, v ≤ d.1) (hl : l ∈ d.2) :
    IsConnected (tetrahedraSpace (componentList d l) : Set (Fin (d.1 + 1) → ℝ)) := by
  have hface : ∀ m ∈ d.2, IsConnected (closedFace (memberFace d m)) := fun m hm =>
    ⟨nonempty_closedFace hd hm, (convex_closedFace _).isPreconnected⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_closedFace hd hl
  have key : ∀ m ∈ (componentList d l).2, ∃ C : Set (Fin (d.1 + 1) → ℝ),
      C ⊆ tetrahedraSpace (componentList d l) ∧ IsPreconnected C ∧ x₀ ∈ C ∧
        closedFace (memberFace d m) ⊆ C := by
    intro m hm
    replace hm := (mem_componentList_iff hl).1 hm
    induction hm with
    | refl =>
      exact ⟨_, fun x hx => mem_componentList_space_iff.2
        ⟨l, (mem_componentList_iff hl).2 .refl, hx⟩, (hface l hl).2, hx₀, subset_rfl⟩
    | @tail u w hu hw ih =>
      obtain ⟨C, hC, hpre, hx, huC⟩ := ih
      have hmu : u ∈ d.2 := mem_of_mem_componentList hl ((mem_componentList_iff hl).2 hu)
      obtain ⟨v, hvu, hvw⟩ := sharesLabel_iff.1 hw.2
      let i : Fin (d.1 + 1) := ⟨v, Nat.lt_succ_of_le ((hd w hw.1).2 v hvw)⟩
      have hi : ∀ k, v ∈ k → Pi.single i (1 : ℝ) ∈ closedFace (memberFace d k) := fun k hk =>
        ⟨single_mem_stdSimplex ℝ i, fun z hz => Pi.single_eq_of_ne
          (fun h => hz (by subst h; simpa [memberFace, i] using hk)) _⟩
      refine ⟨C ∪ closedFace (memberFace d w), union_subset hC fun x hx => ?_,
        hpre.union (Pi.single i 1) (huC (hi u hvu)) (hi w hvw) (hface w hw.1).2,
        Or.inl hx, subset_union_right⟩
      exact mem_componentList_space_iff.2 ⟨w, (mem_componentList_iff hl).2 (hu.tail hw), hx⟩
  obtain ⟨C, hC, -, hx₀C, -⟩ := key l ((mem_componentList_iff hl).2 .refl)
  refine ⟨⟨x₀, hC hx₀C⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
  obtain ⟨m, hm, hym⟩ := mem_componentList_space_iff.1 hy
  obtain ⟨D, hD, hpre, hx, hmD⟩ := key m hm
  exact ⟨D, hD, hx, hmD hym, hpre⟩

/-- **The space of a component is a connected component.** -/
theorem connectedComponentIn_eq (hd : ∀ m ∈ d.2, m ≠ [] ∧ ∀ v ∈ m, v ≤ d.1) (hl : l ∈ d.2)
    {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace (componentList d l)) :
    connectedComponentIn (tetrahedraSpace d) x = tetrahedraSpace (componentList d l) := by
  have hxd := tetrahedraSpace_componentList_subset hl hx
  refine subset_antisymm ?_ ((isConnected_componentList hd hl).isPreconnected
    |>.subset_connectedComponentIn hx (tetrahedraSpace_componentList_subset hl))
  rw [connectedComponentIn_eq_image hxd]
  rintro _ ⟨z, hz, rfl⟩
  exact (isClopen_componentList_space hl).connectedComponent_subset hx hz

/-- Every point lies in a listed component. -/
theorem exists_mem_componentsList {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d) :
    ∃ l ∈ d.2, componentList d l ∈ componentsList d ∧
      x ∈ tetrahedraSpace (componentList d l) := by
  obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace_iff.1 hx
  exact ⟨m, hm, List.mem_map_of_mem hm,
    mem_componentList_space_iff.2 ⟨m, (mem_componentList_iff hm).2 .refl, hxm⟩⟩

end NormalSurfaces.Haken
