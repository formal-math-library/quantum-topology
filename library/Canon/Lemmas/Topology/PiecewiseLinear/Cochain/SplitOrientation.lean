/-
The orientation and the boundary of a complex with a subdivided edge.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SplitEdge
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Orientations and boundaries under subdivision of an edge

In a complex of dimension at most `m` each simplex at the edge has two halves, oriented as it is,
and the free faces of the subdivided complex are the halves of the free faces.

## Main results

* `SimplicialCochain.splitOrientation`: the orientation of the halves.
* `SimplicialCochain.boundary_splitEdge`: the boundary of the subdivided complex.
* `SimplicialCochain.sum_splitOrientation`: each old simplex is covered once.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {a b : E} {θ : ℝ} {hab : a ≠ b} {h0 : 0 < θ} {h1 : θ < 1} {m : ℕ}

/-- The faces of the subdivided complex that avoid the new point, and those through it. -/
theorem mem_splitEdge_cases (hp : AffineMap.lineMap a b θ ∉ K.vertices) {s : Finset E}
    (hs : s ∈ (K.splitEdge hab h0 h1).faces) :
    (AffineMap.lineMap a b θ ∉ s ∧ s ∈ K.faces ∧ ¬{a, b} ⊆ s) ∨
      (AffineMap.lineMap a b θ ∈ s ∧
        ¬{a, b} ⊆ s.erase (AffineMap.lineMap a b θ) ∧
        s.erase (AffineMap.lineMap a b θ) ∪ {a, b} ∈ K.faces) := by
  rcases (mem_faces_splitEdge_iff hab h0 h1).1 hs with ⟨h, h'⟩ | ⟨t, h, h', rfl⟩
  · exact Or.inl ⟨notMem_of_notMem_vertices hp h, h, h'⟩
  · refine Or.inr ⟨mem_insert_self _ _, ?_⟩
    rw [erase_insert fun hpt => notMem_of_notMem_vertices hp h' (mem_union_left _ hpt)]
    exact ⟨h, h'⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- The union with both ends has one or two points more. -/
theorem card_union_ends (hab : a ≠ b) {t : Finset E} (h : ¬{a, b} ⊆ t) :
    (a ∈ t ∨ b ∈ t) ∧ (t ∪ {a, b}).card = t.card + 1 ∨
      (a ∉ t ∧ b ∉ t) ∧ (t ∪ {a, b}).card = t.card + 2 := by
  by_cases ha : a ∈ t
  · have hb : b ∉ t := fun hb => h (by simp [insert_subset_iff, ha, hb])
    refine Or.inl ⟨Or.inl ha, ?_⟩
    rw [show t ∪ {a, b} = insert b t by ext; simp; grind, card_insert_of_notMem hb]
  · by_cases hb : b ∈ t
    · refine Or.inl ⟨Or.inr hb, ?_⟩
      rw [show t ∪ {a, b} = insert a t by ext; simp; grind, card_insert_of_notMem ha]
    · refine Or.inr ⟨⟨ha, hb⟩, ?_⟩
      rw [card_union_of_disjoint (by simp [ha, hb]), card_pair hab]

/-- Subdividing an edge keeps the dimension. -/
theorem card_le_splitEdge (hp : AffineMap.lineMap a b θ ∉ K.vertices)
    (hdim : ∀ s ∈ K.faces, s.card ≤ m + 1) :
    ∀ s ∈ (K.splitEdge hab h0 h1).faces, s.card ≤ m + 1 := fun s hs => by
  rcases mem_splitEdge_cases hp hs with ⟨-, h, -⟩ | ⟨hps, h, h'⟩
  · exact hdim s h
  · have h3 := card_erase_add_one hps
    have h4 := hdim _ h'
    rcases card_union_ends hab h with ⟨-, e⟩ | ⟨-, e⟩ <;> omega

variable (K a b θ) in
open Classical in
/-- The sign of a listing: that of the simplex of which it lists a half, or its own. -/
def splitSign (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) (ω : (Fin (m + 1) → E) → ℤ)
    (v : Fin (m + 1) → E) : ℤ :=
  if (K.splitEdge hab h0 h1).IsOrderedFace v then
    if ∃ i, v i = AffineMap.lineMap a b θ then
      ω (Function.update id (AffineMap.lineMap a b θ) a ∘ v) +
        ω (Function.update id (AffineMap.lineMap a b θ) b ∘ v)
    else ω v
  else 0

/-- A top simplex through the new point is the half of one old simplex. -/
theorem exists_half (hp : AffineMap.lineMap a b θ ∉ K.vertices)
    (hdim : ∀ s ∈ K.faces, s.card ≤ m + 1) {v : Fin (m + 1) → E}
    (hv : (K.splitEdge hab h0 h1).IsOrderedFace v) {ip : Fin (m + 1)}
    (hip : v ip = AffineMap.lineMap a b θ) :
    ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ (∃ i, v i = y) ∧ (∀ i, v i ≠ x) ∧
      K.IsOrderedFace (Function.update id (AffineMap.lineMap a b θ) x ∘ v) ∧
      ¬Function.Injective (Function.update id (AffineMap.lineMap a b θ) y ∘ v) := by
  rcases mem_splitEdge_cases hp hv.2 with ⟨h, -, -⟩ | ⟨hps, h, h'⟩
  · exact absurd (hip ▸ mem_image_of_mem v (mem_univ ip)) h
  have hcard : ((univ.image v).erase (AffineMap.lineMap a b θ)).card = m := by
    rw [card_erase_of_mem hps, card_image_of_injective _ hv.1]; simp
  have hone : (a ∈ (univ.image v).erase (AffineMap.lineMap a b θ) ∨ b ∈ (univ.image v).erase (AffineMap.lineMap a b θ)) ∧
      ((univ.image v).erase (AffineMap.lineMap a b θ) ∪ {a, b}).card = m + 1 := by
    rcases card_union_ends hab h with ⟨hh, e⟩ | ⟨-, e⟩
    · exact ⟨hh, by rw [e, hcard]⟩
    · have := hdim _ h'
      omega
  have hpa : (AffineMap.lineMap a b θ) ≠ a := fun e => notMem_of_notMem_vertices hp h' (by simp [e])
  have hpb : (AffineMap.lineMap a b θ) ≠ b := fun e => notMem_of_notMem_vertices hp h' (by simp [e])
  have key : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) → y ∈ (univ.image v).erase (AffineMap.lineMap a b θ) →
      (∃ i, v i = y) ∧ (∀ i, v i ≠ x) ∧ K.IsOrderedFace (Function.update id (AffineMap.lineMap a b θ) x ∘ v) ∧
        ¬Function.Injective (Function.update id (AffineMap.lineMap a b θ) y ∘ v) := by
    intro x y hxy hy
    have hxp : x ≠ (AffineMap.lineMap a b θ) := by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [exact hpa.symm; exact hpb.symm]
    obtain ⟨iy, -, hiy⟩ := mem_image.1 (mem_of_mem_erase hy)
    have hx : ∀ i, v i ≠ x := fun i e => h (by
      have hx' : x ∈ (univ.image v).erase (AffineMap.lineMap a b θ) :=
        mem_erase.2 ⟨hxp, e ▸ mem_image_of_mem v (mem_univ i)⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [insert_subset_iff, hx', hy])
    refine ⟨⟨iy, hiy⟩, hx, ⟨fun i j e => hv.1 ?_, ?_⟩, fun hinj => ?_⟩
    · simp only [Function.comp_apply] at e
      by_cases e1 : v i = (AffineMap.lineMap a b θ) <;> by_cases e2 : v j = (AffineMap.lineMap a b θ)
      · rw [e1, e2]
      · rw [e1, Function.update_self, Function.update_of_ne e2] at e
        exact absurd e.symm (hx j)
      · rw [e2, Function.update_self, Function.update_of_ne e1] at e
        exact absurd e (hx i)
      · rwa [Function.update_of_ne e1, Function.update_of_ne e2] at e
    · convert h' using 1
      ext z
      simp only [mem_image, mem_univ, true_and, mem_union, mem_erase, mem_insert, mem_singleton,
        Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases e1 : v i = (AffineMap.lineMap a b θ)
        · rw [e1, Function.update_self]
          rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> tauto
        · rw [Function.update_of_ne e1]
          exact Or.inl ⟨e1, i, rfl⟩
      · have hyv : ∃ i, Function.update id (AffineMap.lineMap a b θ) x (v i) = y := ⟨iy, by
          rw [hiy, Function.update_of_ne (mem_erase.1 hy).1]; rfl⟩
        have hxv : ∃ i, Function.update id (AffineMap.lineMap a b θ) x (v i) = x := ⟨ip, by rw [hip, Function.update_self]⟩
        rintro (⟨hz, i, rfl⟩ | rfl | rfl)
        · exact ⟨i, by rw [Function.update_of_ne hz]; rfl⟩
        all_goals rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · have : ip = iy := hinj (by
        simp only [Function.comp_apply]
        rw [hip, hiy, Function.update_self, Function.update_of_ne (mem_erase.1 hy).1]
        rfl)
      exact (mem_erase.1 hy).1 (hiy ▸ this ▸ hip)
  rcases hone.1 with hy | hy
  · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, key b a (Or.inr ⟨rfl, rfl⟩) hy⟩
  · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, key a b (Or.inl ⟨rfl, rfl⟩) hy⟩

variable (hp : AffineMap.lineMap a b θ ∉ K.vertices) (hdim : ∀ s ∈ K.faces, s.card ≤ m + 1)
include hp hdim

/-- The sign of a half is that of its simplex. -/
theorem splitSign_half (ω : K.Orientation m) {v : Fin (m + 1) → E}
    (hv : (K.splitEdge hab h0 h1).IsOrderedFace v) {ip : Fin (m + 1)}
    (hip : v ip = AffineMap.lineMap a b θ) {x y : E} (hxy : x = a ∧ y = b ∨ x = b ∧ y = a)
    (hy : ∃ i, v i = y) :
    splitSign K a b θ hab h0 h1 ω.toFun v =
        ω.toFun (Function.update id (AffineMap.lineMap a b θ) x ∘ v) ∧
      K.IsOrderedFace (Function.update id (AffineMap.lineMap a b θ) x ∘ v) := by
  obtain ⟨x', y', hxy', hy', hx', hK, hdeg⟩ := exists_half hp hdim hv hip
  obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = y := by
    obtain ⟨i, hi⟩ := hy
    have := hx' i
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hi this
  refine ⟨?_, hK⟩
  have h0' := ω.toFun_eq_zero _ fun h => hdeg h.1
  rw [splitSign, if_pos hv, if_pos ⟨ip, hip⟩]
  rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

omit hdim in
/-- A simplex off the new point is an old one. -/
theorem isOrderedFace_of_avoid {v : Fin (m + 1) → E}
    (hv : (K.splitEdge hab h0 h1).IsOrderedFace v) (hav : ∀ i, v i ≠ AffineMap.lineMap a b θ) :
    K.IsOrderedFace v := by
  refine ⟨hv.1, ?_⟩
  rcases mem_splitEdge_cases hp hv.2 with ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · obtain ⟨i, -, e⟩ := mem_image.1 h
    exact absurd e (hav i)

/-- Two halves on either side of a face get opposite signs. -/
theorem splitSign_opposite (hm : 0 < m) (ω : K.Orientation m) (x y : E) (g : Fin m → E) (hxy : x ≠ y)
    (hx : (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons x g : Fin (m + 1) → E))
    (hy : (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons y g : Fin (m + 1) → E)) :
    splitSign K a b θ hab h0 h1 ω.toFun (Fin.cons x g) =
      -splitSign K a b θ hab h0 h1 ω.toFun (Fin.cons y g) := by
  set G := Function.update (id : E → E) (AffineMap.lineMap a b θ)
  have hcons : ∀ x z, G x ∘ (Fin.cons z g : Fin (m + 1) → E) = Fin.cons (G x z) (G x ∘ g) :=
    fun x z => (Fin.comp_cons (G x) z g)
  have hgface' : ∀ {z : E} {g' : Fin m → E},
      K.IsOrderedFace (Fin.cons z g' : Fin (m + 1) → E) → univ.image g' ∈ K.faces :=
    fun {z g'} h => K.down_closed h.2 (fun w hw => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hw
        exact mem_image.2 ⟨i.succ, mem_univ _, by simp⟩) ((univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩).image g')
  -- the old simplices of the two sides agree off their first points
  by_cases hpg : ∃ i, g i = (AffineMap.lineMap a b θ)
  · obtain ⟨i, hi⟩ := hpg
    have hxp : x ≠ (AffineMap.lineMap a b θ) := fun e => Fin.succ_ne_zero i (hx.1 (by simp [hi, e]))
    have hyp : y ≠ (AffineMap.lineMap a b θ) := fun e => Fin.succ_ne_zero i (hy.1 (by simp [hi, e]))
    by_cases hend : ∃ j, g j = a ∨ g j = b
    · obtain ⟨j, hj⟩ := hend
      obtain ⟨u, w, huw, hjw⟩ : ∃ u w, (u = a ∧ w = b ∨ u = b ∧ w = a) ∧ g j = w :=
        hj.elim (fun e => ⟨b, a, Or.inr ⟨rfl, rfl⟩, e⟩) fun e => ⟨a, b, Or.inl ⟨rfl, rfl⟩, e⟩
      obtain ⟨e1, k1⟩ := splitSign_half hp hdim ω hx (ip := i.succ) (by simpa using hi) huw
        ⟨j.succ, by simpa using hjw⟩
      obtain ⟨e2, k2⟩ := splitSign_half hp hdim ω hy (ip := i.succ) (by simpa using hi) huw
        ⟨j.succ, by simpa using hjw⟩
      rw [e1, e2]
      rw [hcons] at k1 k2 ⊢
      simp only [G, Function.update_of_ne hxp, Function.update_of_ne hyp, id] at k1 k2 ⊢
      rw [hcons] ; simp only [G, Function.update_of_ne hyp, id]
      exact ω.opposite x y _ hxy (hgface' k1) k1 k2
    · push Not at hend
      have hends : ∀ z, (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons z g : Fin (m + 1) → E) →
          z = a ∨ z = b := fun z hz => by
        obtain ⟨u, w, huw, ⟨k, hk⟩, -⟩ := exists_half hp hdim hz (ip := i.succ) (by simpa using hi)
        refine Fin.cases (fun hk => ?_) (fun k hk => ?_) k hk
        · simp at hk
          rcases huw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> tauto
        · simp at hk
          rcases huw with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact absurd hk (hend k).2
          · exact absurd hk (hend k).1
      obtain ⟨u, w, huw, rfl, rfl⟩ : ∃ u w, (u = a ∧ w = b ∨ u = b ∧ w = a) ∧ x = w ∧ y = u := by
        rcases hends x hx with rfl | rfl <;> rcases hends y hy with rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
        · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
        · exact absurd rfl hxy
      obtain ⟨e1, -⟩ := splitSign_half hp hdim ω hx (ip := i.succ) (by simpa using hi) huw
        ⟨0, by simp⟩
      obtain ⟨e2, -⟩ := splitSign_half hp hdim ω hy (ip := i.succ) (by simpa using hi)
        (x := x) (y := y) (by tauto) ⟨0, by simp⟩
      rw [e1, e2]
      have he : Function.update id (AffineMap.lineMap a b θ) y ∘ (Fin.cons x g : Fin (m + 1) → E) =
          (Function.update id (AffineMap.lineMap a b θ) x ∘ (Fin.cons y g : Fin (m + 1) → E)) ∘ Equiv.swap 0 i.succ := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp [Equiv.swap_apply_left, hi, Function.update_of_ne hxp]
        · rcases eq_or_ne k i with rfl | hk
          · simp [Equiv.swap_apply_right, hi, Function.update_of_ne hyp]
          · have hgk : g k ≠ (AffineMap.lineMap a b θ) := fun e =>
              hk (Fin.succ_injective _ (hx.1 (by simp [e, hi])))
            rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) fun e => hk (Fin.succ_injective _ e)]
            simp [Function.update_of_ne hgk]
      rw [he, ω.toFun_comp_perm, Equiv.Perm.sign_swap (Fin.succ_ne_zero i).symm]
      simp
  · push Not at hpg
    have hK : ∀ {z}, z ≠ (AffineMap.lineMap a b θ) → (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons z g : Fin (m + 1) → E) →
        K.IsOrderedFace (Fin.cons z g : Fin (m + 1) → E) ∧
          splitSign K a b θ hab h0 h1 ω.toFun (Fin.cons z g) = ω.toFun (Fin.cons z g) :=
      fun {z} hz h => by
        have hav : ∀ k, (Fin.cons z g : Fin (m + 1) → E) k ≠ (AffineMap.lineMap a b θ) :=
          Fin.cases (by simpa using hz) (fun k => by simpa using hpg k)
        exact ⟨isOrderedFace_of_avoid hp h hav,
          by rw [splitSign, if_pos h, if_neg fun ⟨k, hk⟩ => hav k hk]⟩
    -- one side may be a half
    have main : ∀ z, z ≠ (AffineMap.lineMap a b θ) → (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons z g : Fin (m + 1) → E) →
        (K.splitEdge hab h0 h1).IsOrderedFace (Fin.cons (AffineMap.lineMap a b θ) g : Fin (m + 1) → E) →
        splitSign K a b θ hab h0 h1 ω.toFun (Fin.cons (AffineMap.lineMap a b θ) g) =
          -splitSign K a b θ hab h0 h1 ω.toFun (Fin.cons z g) := by
      intro z hz hzf hpf
      obtain ⟨u, w, huw, ⟨k, hk⟩, -⟩ := exists_half hp hdim hpf (ip := 0) (by simp)
      obtain ⟨j, rfl⟩ : ∃ j : Fin m, k = j.succ := Fin.eq_succ_of_ne_zero fun e => by
        subst e
        have hpK : w ∈ ({a, b} : Finset E) := by rcases huw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
        rcases mem_splitEdge_cases hp hpf.2 with ⟨h, -, -⟩ | ⟨-, -, h'⟩
        · exact h (mem_image.2 ⟨0, by simp⟩)
        · simp at hk
          exact notMem_of_notMem_vertices hp h' (hk ▸ mem_union_right _ hpK)
      obtain ⟨e1, k1⟩ := splitSign_half hp hdim ω hpf (ip := 0) (by simp) huw ⟨j.succ, hk⟩
      obtain ⟨k2, e2⟩ := hK hz hzf
      have hupd : Function.update id (AffineMap.lineMap a b θ) u ∘ (Fin.cons (AffineMap.lineMap a b θ) g : Fin (m + 1) → E) = Fin.cons u g := by
        rw [Fin.comp_cons, Function.update_self]
        congr 1
        funext k
        exact Function.update_of_ne (hpg k) _ _
      rw [hupd] at e1 k1
      rw [e1, e2]
      refine ω.opposite u z g (fun e => ?_) (hgface' k1) k1 k2
      rcases mem_splitEdge_cases hp hzf.2 with ⟨-, -, h⟩ | ⟨h, -, -⟩
      · refine h ?_
        simp at hk
        have h1' : z ∈ univ.image (Fin.cons z g : Fin (m + 1) → E) := mem_image.2 ⟨0, by simp⟩
        have h2' : w ∈ univ.image (Fin.cons z g : Fin (m + 1) → E) :=
          mem_image.2 ⟨j.succ, by simp [hk]⟩
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩ <;>
          first | exact h2' | exact e ▸ h1'
      · obtain ⟨k, -, hk'⟩ := mem_image.1 h
        refine Fin.cases (fun hk' => hz (by simpa using hk')) (fun k hk' => hpg k (by simpa using hk')) k hk'
    rcases eq_or_ne x (AffineMap.lineMap a b θ) with rfl | hxp
    · exact main y (Ne.symm hxy) hy hx
    rcases eq_or_ne y (AffineMap.lineMap a b θ) with rfl | hyp
    · rw [main x hxy hx hy, neg_neg]
    · obtain ⟨k1, e1⟩ := hK hxp hx
      obtain ⟨k2, e2⟩ := hK hyp hy
      rw [e1, e2]
      exact ω.opposite x y g hxy (hgface' k1) k1 k2

/-- The orientation of the halves. -/
def splitOrientation (hm : 0 < m) (ω : K.Orientation m) :
    (K.splitEdge hab h0 h1).Orientation m where
  toFun := splitSign K a b θ hab h0 h1 ω.toFun
  toFun_eq_zero v h := if_neg h
  toFun_eq_one_or v hv := by
    by_cases h : ∃ i, v i = AffineMap.lineMap a b θ
    · obtain ⟨ip, hip⟩ := h
      obtain ⟨x, y, hxy, hy, -⟩ := exists_half hp hdim hv hip
      obtain ⟨e, k⟩ := splitSign_half hp hdim ω hv hip hxy hy
      rw [e]
      exact ω.toFun_eq_one_or _ k
    · rw [splitSign, if_pos hv, if_neg h]
      push Not at h
      exact ω.toFun_eq_one_or _ (isOrderedFace_of_avoid hp hv h)
  toFun_comp_perm v π := by
    have hex : (∃ i, (v ∘ π) i = AffineMap.lineMap a b θ) ↔ ∃ i, v i = AffineMap.lineMap a b θ :=
      ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
    rw [splitSign, splitSign]
    by_cases hv : (K.splitEdge hab h0 h1).IsOrderedFace v
    · rw [if_pos hv, if_pos ((isOrderedFace_comp_perm v π).2 hv)]
      by_cases h : ∃ i, v i = AffineMap.lineMap a b θ
      · rw [if_pos h, if_pos (hex.2 h), ← Function.comp_assoc, ← Function.comp_assoc,
          ω.toFun_comp_perm, ω.toFun_comp_perm, mul_add]
      · rw [if_neg h, if_neg (mt hex.1 h), ω.toFun_comp_perm]
    · rw [if_neg hv, if_neg (mt (isOrderedFace_comp_perm v π).1 hv), mul_zero]
  opposite x y g hxy _ hx hy := splitSign_opposite hp hdim hm ω x y g hxy hx hy

/-- A listing that the vertex map sends to that of an old simplex is that simplex or its half. -/
theorem eq_half_of_map_eq {u v : Fin (m + 1) → E} (hu : K.IsOrderedFace u)
    (hv : (K.splitEdge hab h0 h1).IsOrderedFace v)
    (he : Function.update id (AffineMap.lineMap a b θ) a ∘ v = u) :
    ((∃ i, u i = a) ∧ (∃ i, u i = b) → v = Function.update id a (AffineMap.lineMap a b θ) ∘ u) ∧
      (¬((∃ i, u i = a) ∧ ∃ i, u i = b) → v = u) := by
  have hpu : ∀ k, u k ≠ AffineMap.lineMap a b θ := fun k h =>
    notMem_of_notMem_vertices hp hu.2 (h ▸ mem_image_of_mem u (mem_univ k))
  by_cases h : ∃ i, v i = AffineMap.lineMap a b θ
  · obtain ⟨ip, hip⟩ := h
    have hua : u ip = a := by rw [← he]; simp [hip]
    have key : ∀ k, v k = if u k = a then AffineMap.lineMap a b θ else u k := fun k => by
      by_cases hk : v k = AffineMap.lineMap a b θ
      · rw [if_pos (by rw [← he]; simp [hk]), hk]
      · have hvk : u k = v k := by rw [← he]; simp [hk]
        by_cases hka : u k = a
        · exact absurd (hu.1 (hka.trans hua.symm) ▸ hip) hk
        · rw [if_neg hka, hvk]
    have hboth : (∃ i, u i = a) ∧ ∃ i, u i = b := by
      refine ⟨⟨ip, hua⟩, ?_⟩
      obtain ⟨x, y, hxy, ⟨k, hk⟩, hx, -⟩ := exists_half hp hdim hv hip
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h' := key k
        by_cases hka : u k = x
        · rw [if_pos hka, hk] at h'
          have hpK : AffineMap.lineMap x y θ ∈ univ.image v :=
            mem_image.2 ⟨ip, mem_univ _, hip⟩
          rcases mem_splitEdge_cases hp hv.2 with ⟨h, -, -⟩ | ⟨-, -, h''⟩
          · exact absurd hpK h
          · exact absurd (mem_union_right _ (by simp [← h']))
              (notMem_of_notMem_vertices hp h'')
        · rw [if_neg hka, hk] at h'
          exact ⟨k, h'.symm⟩
      · -- the remaining end would be repeated by the vertex map
        exfalso
        have h' := key k
        by_cases hka : u k = y
        · rw [if_pos hka, hk] at h'
          exact hpu k (hka.trans h')
        · rw [if_neg hka, hk] at h'
          exact hka h'.symm
    refine ⟨fun _ => funext fun k => ?_, fun h => absurd hboth h⟩
    rw [key k]
    by_cases hka : u k = a
    · simp [hka]
    · simp [hka]
  · push Not at h
    have hvu : v = u := by rw [← he]; funext k; simp [h k]
    refine ⟨fun hboth => ?_, fun _ => hvu⟩
    subst hvu
    rcases mem_splitEdge_cases hp hv.2 with ⟨-, -, hn⟩ | ⟨hps, -, -⟩
    · refine absurd (insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩) hn
      · exact mem_image.2 (hboth.1.imp fun i hi => ⟨mem_univ _, hi⟩)
      · exact mem_image.2 (hboth.2.imp fun i hi => ⟨mem_univ _, hi⟩)
    · obtain ⟨i, -, hi⟩ := mem_image.1 hps
      exact absurd hi (h i)

/-- Over each listing of an old simplex the signs of the listings that the vertex map sends to it
add up to its sign. -/
theorem sum_splitOrientation (ω : K.Orientation m) {u : Fin (m + 1) → E} (hu : K.IsOrderedFace u)
    (S : Finset (Fin (m + 1) → E)) (hS : ∀ v, v ∈ S ↔ (K.splitEdge hab h0 h1).IsOrderedFace v) :
    ∑ v ∈ S.filter (fun v => Function.update id (AffineMap.lineMap a b θ) a ∘ v = u),
      splitSign K a b θ hab h0 h1 ω.toFun v = ω.toFun u := by
  have hpu : ∀ k, u k ≠ AffineMap.lineMap a b θ := fun k h =>
    notMem_of_notMem_vertices hp hu.2 (h ▸ mem_image_of_mem u (mem_univ k))
  have hlift : ∀ v, (K.splitEdge hab h0 h1).IsOrderedFace v →
      Function.update id (AffineMap.lineMap a b θ) a ∘ v = u → _ :=
    fun v hv he => eq_half_of_map_eq hp hdim hu hv he
  by_cases hboth : (∃ i, u i = a) ∧ ∃ i, u i = b
  · have hv := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp hu).2 hboth a
      (Or.inl rfl)
    obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := hboth
    have e : Function.update id (AffineMap.lineMap a b θ) a ∘
        Function.update id a (AffineMap.lineMap a b θ) ∘ u = u := funext fun k => by
      by_cases hk : u k = a
      · simp [hk]
      · simp [hk, hpu k]
    rw [sum_eq_single (Function.update id a (AffineMap.lineMap a b θ) ∘ u)]
    · obtain ⟨e1, -⟩ := splitSign_half hp hdim ω hv (ip := ia) (by simp [hia]) (x := a) (y := b)
        (Or.inl ⟨rfl, rfl⟩) ⟨ib, by simp [hib, hab.symm]⟩
      rw [e1, e]
    · intro v hv' hne
      obtain ⟨hvS, he⟩ := mem_filter.1 hv'
      exact absurd ((hlift v ((hS v).1 hvS) he).1 ⟨⟨ia, hia⟩, ib, hib⟩) hne
    · exact fun h => absurd (mem_filter.2 ⟨(hS _).2 hv, e⟩) h
  · have hv := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp hu).1 (by grind)
    rw [sum_eq_single u]
    · rw [splitSign, if_pos hv, if_neg fun ⟨k, hk⟩ => hpu k hk]
    · intro v hv' hne
      obtain ⟨hvS, he⟩ := mem_filter.1 hv'
      exact absurd ((hlift v ((hS v).1 hvS) he).2 hboth) hne
    · intro h
      have he : Function.update id (AffineMap.lineMap a b θ) a ∘ u = u :=
        funext fun k => Function.update_of_ne (hpu k) _ _
      refine absurd ?_ h
      rw [mem_filter]
      exact ⟨(hS u).2 hv, he⟩

omit hdim in
/-- Away from both ends at once the subdivided complex has the faces of the old one. -/
theorem mem_splitEdge_iff_of_avoid {s : Finset E} (hps : AffineMap.lineMap a b θ ∉ s) :
    s ∈ (K.splitEdge hab h0 h1).faces ↔ s ∈ K.faces ∧ ¬{a, b} ⊆ s := by
  constructor
  · intro h
    rcases mem_splitEdge_cases hp h with h | ⟨h, -⟩
    exacts [h.2, absurd h hps]
  · exact fun h => (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl h)

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] hp hdim in
/-- Unique existence passes along a bijection. -/
theorem existsUnique_iff_of_inverse {P Q : Finset E → Prop} (Φ Ψ : Finset E → Finset E)
    (hΦ : ∀ z, P z → Q (Φ z) ∧ Ψ (Φ z) = z) (hΨ : ∀ w, Q w → P (Ψ w) ∧ Φ (Ψ w) = w) :
    (∃! z, P z) ↔ ∃! w, Q w := by
  constructor
  · rintro ⟨z, hz, huniq⟩
    exact ⟨Φ z, (hΦ z hz).1, fun w hw => by rw [← (hΨ w hw).2, huniq _ (hΨ w hw).1]⟩
  · rintro ⟨w, hw, huniq⟩
    exact ⟨Ψ w, (hΨ w hw).1, fun z hz => by rw [← (hΦ z hz).2, huniq _ (hΦ z hz).1]⟩

/-- A face off the new point is free when it is free in the old complex. -/
theorem existsUnique_avoid_iff {u : Finset E} (hu : u ∈ (K.splitEdge hab h0 h1).faces)
    (hpu : AffineMap.lineMap a b θ ∉ u) (hc : u.card = m) :
    (∃! z, z ∈ (K.splitEdge hab h0 h1).faces ∧ u ⊆ z ∧ z.card = m + 1) ↔
      ∃! z, z ∈ K.faces ∧ u ⊆ z ∧ z.card = m + 1 := by
  obtain ⟨huK, hnab⟩ := (mem_splitEdge_iff_of_avoid hp hpu).1 hu
  refine existsUnique_iff_of_inverse
    (fun z => if AffineMap.lineMap a b θ ∈ z then u ∪ {a, b} else z)
    (fun w => if {a, b} ⊆ w then insert (AffineMap.lineMap a b θ) u else w)
    (fun z ⟨hz, huz, hzc⟩ => ?_) fun w ⟨hw, huw, hwc⟩ => ?_
  · by_cases hpz : AffineMap.lineMap a b θ ∈ z
    · rcases mem_splitEdge_cases hp hz with ⟨h, -, -⟩ | ⟨-, h, h'⟩
      · exact absurd hpz h
      have e : z.erase (AffineMap.lineMap a b θ) = u := (eq_of_subset_of_card_le
        (fun x hx => mem_erase.2 ⟨fun he => hpu (by rw [← he]; exact hx), huz hx⟩)
        (by rw [card_erase_of_mem hpz, hzc, hc]; omega)).symm
      rw [e] at h h'
      have := hdim _ h'
      have hcard : (u ∪ {a, b}).card = m + 1 := by
        rcases card_union_ends hab h with ⟨-, e'⟩ | ⟨-, e'⟩ <;> omega
      simp only [hpz, if_true]
      rw [if_pos subset_union_right, ← e, insert_erase hpz, e]
      exact ⟨⟨h', subset_union_left, hcard⟩, rfl⟩
    · obtain ⟨hzK, hn⟩ := (mem_splitEdge_iff_of_avoid hp hpz).1 hz
      simp only [hpz, if_false, hn]
      exact ⟨⟨hzK, huz, hzc⟩, trivial⟩
  · by_cases hab' : {a, b} ⊆ w
    · have hcard : (u ∪ {a, b}).card = m + 1 := by
        have := card_le_card (union_subset huw hab')
        rcases card_union_ends hab hnab with ⟨-, e'⟩ | ⟨-, e'⟩ <;> omega
      have e : u ∪ {a, b} = w :=
        eq_of_subset_of_card_le (union_subset huw hab') (by omega)
      simp only [hab', if_true, mem_insert_self]
      refine ⟨⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨u, hnab, e.symm ▸ hw, rfl⟩),
        subset_insert _ _, by rw [card_insert_of_notMem hpu, hc]⟩, e⟩
    · simp only [hab', if_false, notMem_of_notMem_vertices hp hw]
      exact ⟨⟨(mem_splitEdge_iff_of_avoid hp (notMem_of_notMem_vertices hp hw)).2 ⟨hw, hab'⟩,
        huw, hwc⟩, trivial⟩

omit hdim in
/-- A face through the new point and one end is free when the face that it halves is free. -/
theorem existsUnique_half_iff {t : Finset E} {x y : E} (hxy : x = a ∧ y = b ∨ x = b ∧ y = a)
    (hx : x ∈ t) (hy : y ∉ t) (ht : insert y t ∈ K.faces) (hc : t.card + 1 = m) :
    (∃! z, z ∈ (K.splitEdge hab h0 h1).faces ∧ insert (AffineMap.lineMap a b θ) t ⊆ z ∧
        z.card = m + 1) ↔
      ∃! z, z ∈ K.faces ∧ insert y t ⊆ z ∧ z.card = m + 1 := by
  have hab' : ({a, b} : Finset E) = {x, y} := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, pair_comm _ _]
  refine existsUnique_iff_of_inverse
    (fun z => insert y (z.erase (AffineMap.lineMap a b θ)))
    (fun w => insert (AffineMap.lineMap a b θ) (w.erase y))
    (fun z ⟨hz, huz, hzc⟩ => ?_) fun w ⟨hw, huw, hwc⟩ => ?_
  · rcases mem_splitEdge_cases hp hz with ⟨h, -, -⟩ | ⟨hpz, h, h'⟩
    · exact absurd (huz (mem_insert_self _ _)) h
    have hpt : AffineMap.lineMap a b θ ∉ t := fun h'' =>
      notMem_of_notMem_vertices hp ht (mem_insert_of_mem h'')
    have hxz : x ∈ z.erase (AffineMap.lineMap a b θ) :=
      mem_erase.2 ⟨fun e => hpt (e ▸ hx), huz (mem_insert_of_mem hx)⟩
    have hyz : y ∉ z.erase (AffineMap.lineMap a b θ) := fun hyz => h (by
      rw [hab']; exact insert_subset_iff.2 ⟨hxz, singleton_subset_iff.2 hyz⟩)
    have e : z.erase (AffineMap.lineMap a b θ) ∪ {a, b} =
        insert y (z.erase (AffineMap.lineMap a b θ)) := by
      rw [hab']; ext w; simp; grind
    refine ⟨⟨e ▸ h', insert_subset_insert _ fun w hw =>
      mem_erase.2 ⟨fun e => hpt (e ▸ hw), huz (mem_insert_of_mem hw)⟩, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hyz, card_erase_of_mem hpz, hzc]
      omega
    · simp only [erase_insert hyz, insert_erase hpz]
  · have hpw := notMem_of_notMem_vertices hp hw
    have hyw : y ∈ w := huw (mem_insert_self _ _)
    have hpwy : AffineMap.lineMap a b θ ∉ w.erase y := fun h => hpw (mem_of_mem_erase h)
    refine ⟨⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨w.erase y, ?_, ?_, rfl⟩),
      insert_subset_insert _ fun v hv =>
        mem_erase.2 ⟨fun e => hy (e ▸ hv), huw (mem_insert_of_mem hv)⟩, ?_⟩, ?_⟩
    · rw [hab']
      exact fun h => notMem_erase y w (h (by simp))
    · convert hw using 1
      have hxw : x ∈ w := huw (mem_insert_of_mem hx)
      rw [hab']; ext v; simp; grind
    · rw [card_insert_of_notMem hpwy, card_erase_of_mem hyw, hwc]
      omega
    · simp only [erase_insert hpwy, insert_erase hyw]

/-- The boundary of the subdivided complex is the subdivided boundary. -/
theorem boundary_splitEdge :
    (K.splitEdge hab h0 h1).boundary m = (K.boundary m).splitEdge hab h0 h1 := by
  have hfree : ∀ {s : Finset E} {x y : E}, (x = a ∧ y = b ∨ x = b ∧ y = a) → s ∈ K.faces →
      x ∈ s → y ∈ s → s.card = m → (∃! z, z ∈ K.faces ∧ s ⊆ z ∧ z.card = m + 1) →
      insert (AffineMap.lineMap a b θ) (s.erase y) ∈ (K.splitEdge hab h0 h1).faces ∧
        (insert (AffineMap.lineMap a b θ) (s.erase y)).card = m ∧
        ∃! z, z ∈ (K.splitEdge hab h0 h1).faces ∧
          insert (AffineMap.lineMap a b θ) (s.erase y) ⊆ z ∧ z.card = m + 1 := by
    intro s x y hxy hs hx hy hc hu
    have hpw : AffineMap.lineMap a b θ ∉ s.erase y := fun h =>
      notMem_of_notMem_vertices hp hs (mem_of_mem_erase h)
    have hxne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
    have hcs : (s.erase y).card + 1 = m := by rw [card_erase_add_one hy, hc]
    refine ⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨s.erase y, ?_, ?_, rfl⟩), ?_,
      (existsUnique_half_iff hp hxy (mem_erase.2 ⟨hxne, hx⟩) (notMem_erase y s)
        (by rwa [insert_erase hy]) hcs).2 (by simpa [insert_erase hy] using hu)⟩
    · intro h
      rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact notMem_erase _ s (h (by simp))
    · convert hs using 1
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext v <;> simp <;> grind
    · rw [card_insert_of_notMem hpw, hcs]
  refine SimplicialComplex.ext (Set.ext fun v => ⟨?_, fun hv => ?_⟩)
  · rintro ⟨hv, u, hu, hvu, hc, huniq⟩
    refine (mem_faces_splitEdge_iff hab h0 h1).2 ?_
    rcases mem_splitEdge_cases hp hu with ⟨hpu, huK, hnab⟩ | ⟨hpu, hnab, hK⟩
    · exact Or.inl ⟨⟨K.down_closed huK hvu ((K.splitEdge hab h0 h1).nonempty_of_mem_faces hv), u,
        huK, hvu, hc, (existsUnique_avoid_iff hp hdim hu hpu hc).1 huniq⟩,
        fun h => hnab (h.trans hvu)⟩
    obtain ⟨t, hpt, rfl⟩ : ∃ t, AffineMap.lineMap a b θ ∉ t ∧
        u = insert (AffineMap.lineMap a b θ) t :=
      ⟨_, notMem_erase _ _, (insert_erase hpu).symm⟩
    rw [erase_insert hpt] at hnab hK
    rw [card_insert_of_notMem hpt] at hc
    rcases card_union_ends hab hnab with ⟨hend, hcard⟩ | ⟨⟨ha, hb⟩, hcard⟩
    swap
    · exfalso
      obtain ⟨z, -, hz⟩ := huniq
      have key : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) →
          insert (AffineMap.lineMap a b θ) (insert x t) = z := fun x y hxy => by
        have hxt : x ∉ t := by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
        have hpx : AffineMap.lineMap a b θ ≠ x := fun e => notMem_of_notMem_vertices hp hK (by
          rw [e]; rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
        refine hz _ ⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨insert x t, ?_, ?_, rfl⟩),
          insert_subset_insert _ (subset_insert _ _), ?_⟩
        · intro h
          have := h (show y ∈ ({a, b} : Finset E) by
            rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab, hab.symm, ha, hb] at this
        · convert hK using 1
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext w <;> simp <;> grind
        · rw [card_insert_of_notMem (by simp [hpx, hpt]), card_insert_of_notMem hxt, hc]
      have e := (key a b (Or.inl ⟨rfl, rfl⟩)).trans (key b a (Or.inr ⟨rfl, rfl⟩)).symm
      have := e ▸ mem_insert_of_mem (mem_insert_self a t)
      rcases mem_insert.1 this with h | h
      · exact notMem_of_notMem_vertices hp hK (by rw [← h]; simp)
      · simp [hab, ha] at h
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ x ∈ t ∧ y ∉ t := by
      rcases hend with h | h
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h, fun h' => hnab (by simp [insert_subset_iff, h, h'])⟩
      · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, h, fun h' => hnab (by simp [insert_subset_iff, h, h'])⟩
    have e : t ∪ {a, b} = insert y t := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext w <;> simp <;> grind
    rw [e] at hK
    have hsfree := (existsUnique_half_iff hp hxy hx hy hK hc).1 huniq
    have hsB : ∀ w ⊆ insert y t, w.Nonempty → w ∈ (K.boundary m).faces := fun w hw hne =>
      ⟨K.down_closed hK hw hne, _, hK, hw, by rw [card_insert_of_notMem hy, hc], hsfree⟩
    by_cases hpv : AffineMap.lineMap a b θ ∈ v
    · refine Or.inr ⟨v.erase (AffineMap.lineMap a b θ), fun h => hnab fun w hw => ?_,
        hsB _ ?_ ((insert_nonempty a {b}).mono subset_union_right), (insert_erase hpv).symm⟩
      · obtain ⟨h1', h2'⟩ := mem_erase.1 (h hw)
        exact (mem_insert.1 (hvu h2')).resolve_left h1'
      · rw [← e]
        refine union_subset_union_left fun w hw => ?_
        obtain ⟨h1', h2'⟩ := mem_erase.1 hw
        exact (mem_insert.1 (hvu h2')).resolve_left h1'
    · have hvt : v ⊆ t := fun w hw => (mem_insert.1 (hvu hw)).resolve_left fun e => hpv (e ▸ hw)
      exact Or.inl ⟨hsB v (hvt.trans (subset_insert _ _))
        ((K.splitEdge hab h0 h1).nonempty_of_mem_faces hv), fun h => hnab (h.trans hvt)⟩
  rcases (mem_faces_splitEdge_iff hab h0 h1).1 hv with
    ⟨⟨hvK, s, hs, hvs, hc, huniq⟩, hnab⟩ | ⟨t, hnab, ⟨-, s, hs, hts, hc, huniq⟩, rfl⟩
  · have hv' := (mem_faces_splitEdge_iff (K := K) hab h0 h1).2 (Or.inl ⟨hvK, hnab⟩)
    by_cases habs : {a, b} ⊆ s
    · obtain ⟨x, y, hxy, hyv⟩ : ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ y ∉ v := by
        by_cases h : b ∈ v
        · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun h' => hnab (by simp [insert_subset_iff, h, h'])⟩
        · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
      obtain ⟨hxs, hys⟩ : x ∈ s ∧ y ∈ s := by
        rw [insert_subset_iff, singleton_subset_iff] at habs
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      obtain ⟨h1', h2', h3'⟩ := hfree hxy hs hxs hys hc huniq
      exact ⟨hv', _, h1', fun w hw => mem_insert_of_mem
        (mem_erase.2 ⟨fun e => hyv (e ▸ hw), hvs hw⟩), h2', h3'⟩
    · have hps := notMem_of_notMem_vertices hp hs
      have hs' := (mem_splitEdge_iff_of_avoid (hab := hab) (h0 := h0) (h1 := h1) hp hps).2
        ⟨hs, habs⟩
      exact ⟨hv', s, hs', hvs, hc, (existsUnique_avoid_iff hp hdim hs' hps hc).2 huniq⟩
  · obtain ⟨x, y, hxy, hyt⟩ : ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ y ∉ t := by
      by_cases h : b ∈ t
      · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun h' => hnab (by simp [insert_subset_iff, h, h'])⟩
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
    obtain ⟨hxs, hys⟩ : x ∈ s ∧ y ∈ s := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hts (by simp), hts (by simp)⟩
    obtain ⟨h1', h2', h3'⟩ := hfree hxy hs hxs hys hc huniq
    refine ⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨t, hnab, ?_, rfl⟩), _, h1',
      insert_subset_insert _ fun w hw =>
        mem_erase.2 ⟨fun e => hyt (e ▸ hw), hts (mem_union_left _ hw)⟩, h2', h3'⟩
    exact K.down_closed hs hts ((insert_nonempty a {b}).mono subset_union_right)

end SimplicialCochain
