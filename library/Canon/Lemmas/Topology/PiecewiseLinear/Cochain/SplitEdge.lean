/-
The cohomology of a pair is unchanged by subdividing an edge.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Stellar
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative

/-!
# Subdivision of an edge

The map that sends the new vertex to one end of the edge induces a bijection: a cochain on the
subdivided complex gives one on the old complex by adding the values on the two halves of each
simplex at the edge, and the difference is the coboundary of the values with that end in front.

## Main results

* `SimplicialCochain.isPairMap_splitEdge`: the map to the old pair.
* `SimplicialCochain.bijective_map_splitEdge`: it induces a bijection.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K L : SimplicialComplex ℝ E}
  {a b : E} {θ : ℝ} {hab : a ≠ b} {h0 : 0 < θ} {h1 : θ < 1} {n : ℕ}

omit [DecidableEq E] in
/-- A new point is no point of a face. -/
theorem notMem_of_notMem_vertices {p : E} (hp : p ∉ K.vertices) {s : Finset E} (hs : s ∈ K.faces) :
    p ∉ s := fun h => hp (K.down_closed hs (by simpa using h) (singleton_nonempty p))

/-- Sending the new vertex to an end of the edge gives a simplicial map. -/
theorem image_update_mem_faces (hp : AffineMap.lineMap a b θ ∉ K.vertices) {s : Finset E}
    (hs : s ∈ (K.splitEdge hab h0 h1).faces) :
    s.image (Function.update id (AffineMap.lineMap a b θ) a) ∈ K.faces := by
  rcases (mem_faces_splitEdge_iff hab h0 h1).1 hs with ⟨hs, -⟩ | ⟨t, -, ht, rfl⟩
  · have e : s.image (Function.update id (AffineMap.lineMap a b θ) a) = s.image id :=
      image_congr fun x hx => Function.update_of_ne
        (fun h => notMem_of_notMem_vertices hp hs (by rw [← h]; exact hx)) _ _
    rwa [e, image_id]
  · refine K.down_closed ht (image_subset_iff.2 fun x hx => ?_) (insert_nonempty _ _ |>.image _)
    rcases eq_or_ne x (AffineMap.lineMap a b θ) with rfl | h
    · simp
    · rw [Function.update_of_ne h]
      exact mem_union_left _ ((mem_insert.1 hx).resolve_left h)

/-- The map to the old pair. -/
theorem isPairMap_splitEdge (hsub : L.faces ⊆ K.faces)
    (hp : AffineMap.lineMap a b θ ∉ K.vertices) :
    IsPairMap (K.splitEdge hab h0 h1) (L.splitEdge hab h0 h1) K L
      (Function.update id (AffineMap.lineMap a b θ) a) :=
  ⟨fun _ hs => image_update_mem_faces hp hs,
    fun _ hs => image_update_mem_faces (fun h => hp (hsub h)) hs⟩

/-- A face without both ends stays, and one with both has two halves. -/
theorem isOrderedFace_splitEdge (hp : AffineMap.lineMap a b θ ∉ K.vertices)
    {u : Fin (n + 1) → E} (hu : K.IsOrderedFace u) :
    ((∀ i, u i ≠ a) ∨ (∀ i, u i ≠ b) → (K.splitEdge hab h0 h1).IsOrderedFace u) ∧
      ((∃ i, u i = a) ∧ (∃ i, u i = b) → ∀ x, x = a ∨ x = b →
        (K.splitEdge hab h0 h1).IsOrderedFace
          (Function.update id x (AffineMap.lineMap a b θ) ∘ u)) := by
  constructor
  · intro h
    refine ⟨hu.1, (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨hu.2, fun h' => ?_⟩)⟩
    rcases h with h | h
    · obtain ⟨i, -, hi⟩ := mem_image.1 (h' (mem_insert_self a _)); exact h i hi
    · obtain ⟨i, -, hi⟩ := mem_image.1 (h' (mem_insert_of_mem (mem_singleton_self b)))
      exact h i hi
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ x hx
    set p := AffineMap.lineMap a b θ
    have hpu : ∀ k, u k ≠ p := fun k h =>
      notMem_of_notMem_vertices hp hu.2 (h ▸ mem_image_of_mem u (mem_univ k))
    refine ⟨fun k l h => hu.1 ?_, ?_⟩
    · by_cases hk : u k = x <;> by_cases hl : u l = x
      · rw [hk, hl]
      · simp [hk, hl] at h; exact absurd h.symm (hpu l)
      · simp [hk, hl] at h; exact absurd h (hpu k)
      · simpa [hk, hl] using h
    refine (mem_faces_splitEdge_iff hab h0 h1).2
      (Or.inr ⟨(univ.image u).erase x, ?_, ?_, ?_⟩)
    · intro h
      rcases hx with rfl | rfl
      · exact notMem_erase x _ (h (mem_insert_self x _))
      · exact notMem_erase x _ (h (mem_insert_of_mem (mem_singleton_self x)))
    · convert hu.2 using 1
      ext y
      simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (⟨-, h⟩ | rfl | rfl)
        exacts [h, ⟨i, hi⟩, ⟨j, hj⟩]
      · intro h
        rcases eq_or_ne y x with rfl | hy
        · exact Or.inr hx
        · exact Or.inl ⟨hy, h⟩
    · ext y
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : u k = x
        · exact Or.inl (by simp [hk, p])
        · exact Or.inr (by simp [hk])
      · rintro (rfl | ⟨hy, k, rfl⟩)
        · obtain ⟨k, hk⟩ : ∃ k, u k = x := by
            rcases hx with rfl | rfl
            exacts [⟨i, hi⟩, ⟨j, hj⟩]
          exact ⟨k, by simp [hk, p]⟩
        · exact ⟨k, by simp [hy]⟩

variable (K a b θ) in
open Classical in
/-- The sum of the values on the halves of a simplex at the edge. -/
def gather (φ : (Fin (n + 1) → E) → ℝ) (u : Fin (n + 1) → E) : ℝ :=
  if K.IsOrderedFace u then
    if (∃ i, u i = a) ∧ ∃ i, u i = b then
      φ (Function.update id b (AffineMap.lineMap a b θ) ∘ u) +
        φ (Function.update id a (AffineMap.lineMap a b θ) ∘ u)
    else φ u
  else 0

theorem gather_mem_cochains (hsub : L.faces ⊆ K.faces)
    (hp : AffineMap.lineMap a b θ ∉ K.vertices) {φ : (Fin (n + 1) → E) → ℝ}
    (hφ : φ ∈ cochains (K.splitEdge hab h0 h1) (L.splitEdge hab h0 h1) n) :
    gather K a b θ φ ∈ cochains K L n := by
  refine ⟨fun u π => ?_, fun u h => if_neg h, fun u hu => ?_⟩
  · have hex : ∀ x, (∃ i, (u ∘ π) i = x) ↔ ∃ i, u i = x := fun x =>
      ⟨fun ⟨i, h⟩ => ⟨π i, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
    rw [gather, gather]
    by_cases hK : K.IsOrderedFace u
    · rw [if_pos hK, if_pos ((isOrderedFace_comp_perm u π).2 hK)]
      by_cases hboth : (∃ i, u i = a) ∧ ∃ i, u i = b
      · rw [if_pos hboth, if_pos ⟨(hex a).2 hboth.1, (hex b).2 hboth.2⟩, ← Function.comp_assoc,
          ← Function.comp_assoc, hφ.1 _ π, hφ.1 _ π, mul_add]
      · rw [if_neg hboth, if_neg fun h => hboth ⟨(hex a).1 h.1, (hex b).1 h.2⟩]
        exact hφ.1 u π
    · rw [if_neg hK, if_neg fun h => hK ((isOrderedFace_comp_perm u π).1 h), mul_zero]
  · rw [gather]
    split_ifs with hK hboth
    · have h := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1)
        (fun h => hp (hsub h)) hu).2 hboth
      rw [hφ.2.2 _ (h b (.inr rfl)), hφ.2.2 _ (h a (.inl rfl)), add_zero]
    · exact hφ.2.2 _ ((isOrderedFace_splitEdge (fun h => hp (hsub h)) hu).1 (by grind))
    · rfl

/-- Adding over the halves commutes with the coboundary. -/
theorem coboundary_gather (hp : AffineMap.lineMap a b θ ∉ K.vertices) (hab : a ≠ b)
    (φ : (Fin (n + 1) → E) → ℝ) (hφ : IsAlternating φ) {u : Fin (n + 2) → E}
    (hu : K.IsOrderedFace u) :
    coboundary E n (gather K a b θ φ) u = gather K a b θ (coboundary E n φ) u := by
  set p := AffineMap.lineMap a b θ with hpdef
  have hpu : ∀ k, u k ≠ p := fun k h =>
    notMem_of_notMem_vertices hp hu.2 (h ▸ mem_image_of_mem u (mem_univ k))
  have hsub : ∀ i : Fin (n + 2), K.IsOrderedFace (u ∘ i.succAbove) := fun i =>
    isOrderedFace_comp hu Fin.succAbove_right_injective
  by_cases hboth : (∃ i, u i = a) ∧ ∃ i, u i = b
  · obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := hboth
    have hne : ia ≠ ib := fun h => hab (by rw [← hia, h, hib])
    rw [gather, if_pos hu, if_pos ⟨⟨ia, hia⟩, ib, hib⟩, coboundary_apply, coboundary_apply,
      coboundary_apply, ← sum_add_distrib]
    set A := Function.update (id : E → E) a p with hA
    set B := Function.update (id : E → E) b p with hB
    set v := A ∘ B ∘ u with hv
    have ea : (B ∘ u) ∘ ia.succAbove = v ∘ ia.succAbove := funext fun k => by
      have : B (u (ia.succAbove k)) ≠ a := by
        by_cases h : u (ia.succAbove k) = b
        · simp only [hB, h, Function.update_self]
          exact fun e => hpu ia (hia.trans e.symm)
        · simp only [hB, Function.update_of_ne h, id]
          exact fun e => Fin.succAbove_ne ia k (hu.1 (e.trans hia.symm))
      simp [hv, hA, this]
    have eb : (A ∘ u) ∘ ib.succAbove = v ∘ ib.succAbove := funext fun k => by
      have : u (ib.succAbove k) ≠ b := fun e => Fin.succAbove_ne ib k (hu.1 (e.trans hib.symm))
      simp [hv, hB, this]
    have fa : (A ∘ u) ∘ ia.succAbove = u ∘ ia.succAbove := funext fun k => by
      have : u (ia.succAbove k) ≠ a := fun e => Fin.succAbove_ne ia k (hu.1 (e.trans hia.symm))
      simp [hA, this]
    have fb : (B ∘ u) ∘ ib.succAbove = u ∘ ib.succAbove := funext fun k => by
      have : u (ib.succAbove k) ≠ b := fun e => Fin.succAbove_ne ib k (hu.1 (e.trans hib.symm))
      simp [hB, this]
    have hvp : v ia = p ∧ v ib = p := by
      constructor
      · simp [hv, hA, hB, hia, hab]
      · have : p ≠ a := fun e => hpu ia (hia.trans e.symm)
        simp [hv, hA, hB, hib, this]
    have hzero : ∀ i, i ≠ ia → i ≠ ib → φ (v ∘ i.succAbove) = 0 := fun i h h' => by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.symm
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h'.symm
      exact hφ.eq_zero fun hi => hne (by
        rw [← hk, ← hl, hi (show (v ∘ i.succAbove) k = (v ∘ i.succAbove) l by
          simp [hk, hl, hvp.1, hvp.2])])
    have hcross := hφ.coboundary.eq_zero
      (fun hi => hne (hi (hvp.1.trans hvp.2.symm)) : ¬Function.Injective v)
    rw [coboundary_apply, ← add_sum_erase _ _ (mem_univ ia),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ ib⟩),
      sum_eq_zero (fun i hi => by
        rw [hzero i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi), mul_zero]),
      add_zero] at hcross
    rw [← add_sum_erase _ _ (mem_univ ia),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ ib⟩)]
    conv_rhs => rw [← add_sum_erase _ _ (mem_univ ia),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ ib⟩)]
    have g1 : gather K a b θ φ (u ∘ ia.succAbove) = φ (u ∘ ia.succAbove) := by
      rw [gather, if_pos (hsub ia), if_neg]
      exact fun h => by
        obtain ⟨k, hk⟩ := h.1
        exact Fin.succAbove_ne ia k (hu.1 (hk.trans hia.symm))
    have g2 : gather K a b θ φ (u ∘ ib.succAbove) = φ (u ∘ ib.succAbove) := by
      rw [gather, if_pos (hsub ib), if_neg]
      exact fun h => by
        obtain ⟨k, hk⟩ := h.2
        exact Fin.succAbove_ne ib k (hu.1 (hk.trans hib.symm))
    have g3 : ∑ i ∈ (univ.erase ia).erase ib,
        (-1 : ℝ) ^ (i : ℕ) * gather K a b θ φ (u ∘ i.succAbove) =
        ∑ i ∈ (univ.erase ia).erase ib, ((-1 : ℝ) ^ (i : ℕ) * φ ((B ∘ u) ∘ i.succAbove) +
          (-1 : ℝ) ^ (i : ℕ) * φ ((A ∘ u) ∘ i.succAbove)) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase (mem_of_mem_erase hi)).symm
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hi).symm
      rw [gather, if_pos (hsub i), if_pos ⟨⟨k, by simp [hk, hia]⟩, l, by simp [hl, hib]⟩,
        mul_add]
      rfl
    rw [g1, g2, g3, fa, fb, ea, eb]
    linarith
  · rw [gather, if_pos hu, if_neg hboth, coboundary_apply, coboundary_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [gather, if_pos (hsub i), if_neg fun h => hboth
      ⟨h.1.imp' _ (fun _ h => h), h.2.imp' _ (fun _ h => h)⟩]

/-- Sending the new vertex to an end induces a bijection on cohomology. -/
theorem bijective_map_splitEdge (hsub : L.faces ⊆ K.faces)
    (hp : AffineMap.lineMap a b θ ∉ K.vertices) :
    Function.Bijective ((isPairMap_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hsub hp).map n) := by
  classical
  set p := AffineMap.lineMap a b θ with hpdef
  set w := Function.update (id : E → E) p a with hw
  set hf := isPairMap_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hsub hp
  set K' := K.splitEdge hab h0 h1 with hK'
  set L' := L.splitEdge hab h0 h1 with hL'
  have hpL : p ∉ L.vertices := fun h => hp (hsub h)
  have wp : w p = a := Function.update_self ..
  have wne : ∀ x, x ≠ p → w x = x := fun x hx => Function.update_of_ne hx _ _
  refine ⟨?_, fun c => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    induction c using Submodule.Quotient.induction_on with | _ φ => ?_
    rw [hf.map_mk, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨ψ, hψ, e⟩ := hc
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨gather K a b θ ψ, gather_mem_cochains hsub hp hψ, fun u hu => ?_⟩
    rw [coboundary_gather hp hab ψ hψ.1 hu, gather, if_pos hu]
    have hpu : ∀ k, u k ≠ p := fun k h =>
      notMem_of_notMem_vertices hp hu.2 (h ▸ mem_image_of_mem u (mem_univ k))
    split_ifs with hboth
    · have h := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp hu).2 hboth
      obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := hboth
      have ha' : p ≠ a := fun e => hpu ia (hia.trans e.symm)
      have hb' : p ≠ b := fun e => hpu ib (hib.trans e.symm)
      rw [← e _ (h b (.inr rfl)), ← e _ (h a (.inl rfl))]
      show _ = pullback _ w _ φ.1 _ + pullback _ w _ φ.1 _
      rw [pullback_apply (h b (.inr rfl)), pullback_apply (h a (.inl rfl))]
      have ea : w ∘ Function.update id a p ∘ u = u := funext fun k => by
        by_cases hk : u k = a
        · simp [hk, wp]
        · simp [hk, wne _ (hpu k)]
      have hz : φ.1 (w ∘ Function.update id b p ∘ u) = 0 := φ.2.1.1.eq_zero fun hi => by
        have : ia = ib := hi (show _ = _ by simp [hia, hib, hab, wp, wne a ha'.symm])
        exact hab (by rw [← hia, this, hib])
      rw [ea, hz, zero_add]
      rfl
    · have h := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp hu).1 (by grind)
      rw [← e u h]
      show _ = pullback _ w _ φ.1 u
      rw [pullback_apply h, show w ∘ u = u from funext fun k => wne _ (hpu k)]
      rfl
  · induction c using Submodule.Quotient.induction_on with | _ φ => ?_
    have hS : gather K a b θ φ.1 ∈ cocycles K L (n + 1) :=
      ⟨gather_mem_cochains hsub hp φ.2.1, fun u hu => by
        rw [coboundary_gather hp hab φ.1 φ.2.1.1 hu, gather, if_pos hu]
        split_ifs with hboth
        · have h := (isOrderedFace_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp hu).2 hboth
          rw [φ.2.2 _ (h b (.inr rfl)), φ.2.2 _ (h a (.inl rfl)), add_zero]
        · exact φ.2.2 _ ((isOrderedFace_splitEdge hp hu).1 (by grind))⟩
    refine ⟨Submodule.Quotient.mk ⟨_, hS⟩, ?_⟩
    rw [hf.map_mk, eq_comm, mk_eq_mk]
    let ψ : (Fin (n + 1) → E) → ℝ := fun y =>
      if K'.IsOrderedFace y ∧ (∃ i, y i = p) ∧ ∀ i, y i ≠ b then φ.1 (Fin.cons a y) else 0
    have hψa : IsAlternating ψ := (φ.2.1.1.cons a).indicator fun y π => by
      rw [isOrderedFace_comp_perm]
      exact and_congr_right' (and_congr ⟨fun ⟨i, h⟩ => ⟨π i, h⟩,
        fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩
        ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩)
    have hcone : ∀ {M : SimplicialComplex ℝ E} {m : ℕ} {y : Fin (m + 1) → E}, p ∉ M.vertices →
        (M.splitEdge hab h0 h1).IsOrderedFace y → (∃ i, y i = p) → (∀ i, y i ≠ b) →
        Function.Injective (Fin.cons a y : Fin (m + 2) → E) →
        (M.splitEdge hab h0 h1).IsOrderedFace (Fin.cons a y : Fin (m + 2) → E) := by
      rintro M m y hM hy ⟨i, hi⟩ hb hinj
      refine ⟨hinj, (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ?_)⟩
      rcases (mem_faces_splitEdge_iff hab h0 h1).1 hy.2 with ⟨h, -⟩ | ⟨t, -, ht, et⟩
      · exact absurd (mem_image_of_mem y (mem_univ i)) (hi ▸ notMem_of_notMem_vertices hM h)
      have hpb : p ≠ b := fun e => hb i (hi.trans e)
      have hbt : b ∉ t := fun h => by
        have h' := et.ge (mem_insert_of_mem h)
        obtain ⟨k, -, hk⟩ := mem_image.1 h'
        exact hb k hk
      refine ⟨insert a t, ?_, ?_, ?_⟩
      · intro h
        exact hbt ((mem_insert.1 (h (mem_insert_of_mem (mem_singleton_self b)))).resolve_left
          hab.symm)
      · convert ht using 1
        ext z
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      · rw [Finset.insert_comm, ← et]
        ext z
        simp [Fin.exists_fin_succ, eq_comm]
    refine ⟨ψ, ⟨hψa, fun y hy => if_neg fun h => hy h.1, fun y hy => ?_⟩, fun v hv => ?_⟩
    · by_cases h : K'.IsOrderedFace y ∧ (∃ i, y i = p) ∧ ∀ i, y i ≠ b
      · rw [show ψ y = φ.1 (Fin.cons a y) from if_pos h]
        by_cases hinj : Function.Injective (Fin.cons a y : Fin (n + 2) → E)
        · exact φ.2.1.2.2 _ (hcone hpL hy h.2.1 h.2.2 hinj)
        · exact φ.2.1.1.eq_zero hinj
      · exact if_neg h
    show φ.1 v - pullback K' w _ (gather K a b θ φ.1) v = _
    rw [pullback_apply hv, coboundary_apply]
    by_cases hpv : ∃ i, v i = p
    swap
    · push Not at hpv
      have hvK : univ.image v ∈ K.faces ∧ ¬{a, b} ⊆ univ.image v := by
        rcases (mem_faces_splitEdge_iff hab h0 h1).1 hv.2 with h | ⟨t, -, -, et⟩
        · exact h
        · obtain ⟨k, -, hk⟩ := mem_image.1 (et.ge (mem_insert_self _ _))
          exact absurd hk (hpv k)
      rw [show w ∘ v = v from funext fun k => wne _ (hpv k), gather, if_pos ⟨hv.1, hvK.1⟩,
        if_neg fun h => hvK.2 ?_, sub_self]
      · refine (sum_eq_zero fun i _ => ?_).symm
        rw [show ψ (v ∘ i.succAbove) = 0 from if_neg fun ⟨_, ⟨k, hk⟩, _⟩ => hpv _ hk, mul_zero]
      · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
        exact insert_subset_iff.2 ⟨mem_image.2 ⟨i, by simp, hi⟩,
          singleton_subset_iff.2 (mem_image.2 ⟨j, by simp, hj⟩)⟩
    obtain ⟨ip, hip⟩ := hpv
    obtain ⟨t, hnab, ht, et⟩ : ∃ t : Finset E, ¬{a, b} ⊆ t ∧ t ∪ {a, b} ∈ K.faces ∧
        univ.image v = insert p t := by
      rcases (mem_faces_splitEdge_iff hab h0 h1).1 hv.2 with ⟨h, -⟩ | h
      · exact absurd (mem_image_of_mem v (mem_univ ip)) (hip ▸ notMem_of_notMem_vertices hp h)
      · exact h
    have hpa : p ≠ a := fun e => notMem_of_notMem_vertices hp ht (by simp [e])
    have hpb : p ≠ b := fun e => notMem_of_notMem_vertices hp ht (by simp [e])
    have hψzero : ψ (v ∘ ip.succAbove) = 0 := if_neg fun ⟨_, ⟨k, hk⟩, _⟩ =>
      Fin.succAbove_ne ip k (hv.1 (hk.trans hip.symm))
    have hψcons : ∀ i, i ≠ ip → (∀ k, v k = b → k = i) →
        ψ (v ∘ i.succAbove) = φ.1 (Fin.cons a (v ∘ i.succAbove)) := fun i hi hib => by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi.symm
      exact if_pos ⟨isOrderedFace_comp hv Fin.succAbove_right_injective, ⟨k, by simp [hk, hip]⟩,
        fun l hl => Fin.succAbove_ne i l (hib _ hl)⟩
    have hab' : (∀ k, v k ≠ a) ∨ ∀ k, v k ≠ b := by
      by_contra h
      push Not at h
      obtain ⟨⟨i, hi⟩, j, hj⟩ := h
      refine hnab (insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩)
      · exact (mem_insert.1 (et ▸ mem_image_of_mem v (mem_univ i))).elim
          (fun e => absurd (e.symm.trans hi) hpa) (hi ▸ ·)
      · exact (mem_insert.1 (et ▸ mem_image_of_mem v (mem_univ j))).elim
          (fun e => absurd (e.symm.trans hj) hpb) (hj ▸ ·)
    have hwv : w ∘ v = Function.update v ip a := funext fun k => by
      rcases eq_or_ne k ip with rfl | hk
      · simp [hip, wp]
      · simp [hk, wne _ fun e : v k = p => hk (hv.1 (e.trans hip.symm))]
    by_cases hav : ∃ k, v k = a
    · obtain ⟨ia, hia⟩ := hav
      have hnb : ∀ k, v k ≠ b := hab'.resolve_left fun h => h ia hia
      have hne : ia ≠ ip := fun e => hpa (hip ▸ e ▸ hia)
      rw [gather, if_neg fun h => hne (h.1 (show _ = _ by simp [hia, hip, wp, wne a hpa.symm])),
        sub_zero, sum_eq_single ia (fun i _ hi => ?_) (by simp),
        hψcons ia hne fun k hk => absurd hk (hnb k), φ.2.1.1.apply_cons_succAbove]
      · conv_lhs => rw [← Function.update_eq_self ia v, hia]
      · rcases eq_or_ne i ip with rfl | hi'
        · rw [hψzero, mul_zero]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi.symm
          rw [hψcons i hi' fun k hk => absurd hk (hnb k),
            φ.2.1.1.eq_zero fun hinj => Fin.succ_ne_zero k
              (hinj (show Fin.cons (α := fun _ => E) a _ k.succ =
                Fin.cons (α := fun _ => E) a _ 0 by simp [hk, hia])), mul_zero]
    push Not at hav
    have hwvK : K.IsOrderedFace (w ∘ v) := by
      refine isOrderedFace_map (f := w) (fun s hs => image_update_mem_faces hp hs) hv fun i j h => hv.1 ?_
      simp only [Function.comp_apply] at h
      by_cases h1 : v i = p <;> by_cases h2 : v j = p
      · exact h1.trans h2.symm
      · rw [h1, wp, wne _ h2] at h; exact absurd h.symm (hav _)
      · rw [h2, wp, wne _ h1] at h; exact absurd h (hav _)
      · rwa [wne _ h1, wne _ h2] at h
    rw [gather, if_pos hwvK]
    by_cases hbv : ∃ k, v k = b
    · obtain ⟨ib, hib⟩ := hbv
      have hne : ib ≠ ip := fun e => hpb (hip ▸ e ▸ hib)
      rw [if_pos ⟨⟨ip, by simp [hip, wp]⟩, ib, by simp [hib, wne b hpb.symm]⟩,
        sum_eq_single ib (fun i _ hi => ?_) (by simp), hψcons ib hne fun k hk =>
          hv.1 (hk.trans hib.symm), φ.2.1.1.apply_cons_succAbove]
      · have eA : Function.update id a p ∘ w ∘ v = v := funext fun k => by
          by_cases hk : v k = p
          · simp [hk, wp]
          · simp [wne _ hk, hav k]
        have eB : Function.update id b p ∘ w ∘ v =
            Function.update v ib a ∘ ⇑(Equiv.swap ip ib) := funext fun k => by
          rcases eq_or_ne k ip with rfl | hk
          · simp [hip, hab, wp]
          rcases eq_or_ne k ib with rfl | hk'
          · simp [hib, hne.symm, hip, wne b hpb.symm]
          · have hkb : v k ≠ b := fun e => hk' (hv.1 (e.trans hib.symm))
            simp [hk', Equiv.swap_apply_of_ne_of_ne hk hk',
              wne _ fun e : v k = p => hk (hv.1 (e.trans hip.symm)), Function.update_of_ne hkb]
        rw [eA, eB, φ.2.1.1, Equiv.Perm.sign_swap hne.symm]
        simp
      · rcases eq_or_ne i ip with rfl | hi'
        · rw [hψzero, mul_zero]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi.symm
          rw [show ψ (v ∘ i.succAbove) = 0 from if_neg fun h => h.2.2 k (by simp [hk, hib]),
            mul_zero]
    push Not at hbv
    have hnb : ¬∃ k, (w ∘ v) k = b := fun ⟨k, hk⟩ => by
      by_cases h : v k = p
      · exact hab (by simpa [h, wp] using hk)
      · exact hbv k (by simpa [wne _ h] using hk)
    rw [if_neg fun h => hnb h.2, hwv]
    have hc : coboundary E (n + 1) φ.1 (Fin.cons a v) = 0 := φ.2.2 _ <|
      hcone hp hv ⟨ip, hip⟩ hbv (Fin.cons_injective_iff.2 ⟨by simpa using hav, hv.1⟩)
    rw [coboundary_cons, sub_eq_zero, coboundary_apply] at hc
    rw [hc, ← φ.2.1.1.apply_cons_succAbove, ← add_sum_erase _ _ (mem_univ ip),
      ← add_sum_erase _ _ (mem_univ ip), add_sub_cancel_left, hψzero, mul_zero, zero_add]
    exact sum_congr rfl fun i hi => by
      rw [hψcons i (ne_of_mem_erase hi) fun k hk => absurd hk (hbv k)]

end SimplicialCochain
