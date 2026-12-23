/-
The positive orders of an oriented singular 3-manifold.
-/
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.TuraevViro.CellMoves.Starring

/-!
# The positive orders of an oriented singular 3-manifold

## Main results

* `PreAbstractSimplicialComplex.IsOrientation.isPositiveOrder`: an orientation of a singular
  3-manifold consists of the positive orders of its tetrahedra.
* `PreAbstractSimplicialComplex.IsOrientation.isStarring`: the induced orientation after an edge has
  been starred.
-/

open Function TuraevViro

namespace PreAbstractSimplicialComplex

variable {V : Type} {a b c d : V}

theorem injective_vec_iff : Injective ![a, b, c, d] ↔ [a, b, c, d].Nodup :=
  List.nodup_ofFn.symm

variable [DecidableEq V]

theorem image_vec (a b c d : V) : Finset.univ.image ![a, b, c, d] = {a, b, c, d} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

variable {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- An even permutation of a positive order. -/
theorem IsOrientation.comp_perm_mem (hP : K.IsOrientation P) {t : Fin 4 → V} (ht : t ∈ P)
    {π : Equiv.Perm (Fin 4)} (hπ : π.sign = 1) : t ∘ π ∈ P :=
  (hP.comp_perm_mem_iff (hP.1 t ht).1 (hP.1 t ht).2 π).2 (iff_of_true ht hπ)

/-- One of the orders of a tetrahedron is positive. -/
theorem IsOrientation.vec_mem_or (hP : K.IsOrientation P) {u v : V} (huv : u ≠ v) (hab : a ≠ b)
    (h : {a, b} ∈ (K.link {u, v}).faces) : ![u, v, a, b] ∈ P ∨ ![u, v, b, a] ∈ P := by
  obtain ⟨-, hd, hf⟩ := h
  have hi : Injective ![u, v, a, b] := by
    rw [injective_vec_iff]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    grind
  have hf' : Finset.univ.image ![u, v, a, b] ∈ K.faces := by
    rw [image_vec]
    convert hf using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  refine or_iff_not_imp_left.2 fun hab => ?_
  convert (hP.comp_swap_mem_iff hi hf' (i := 2) (j := 3) (by decide)).2 hab using 1
  funext i
  fin_cases i <;> rfl

/-- Every edge lies in a tetrahedron. -/
theorem IsOrientation.exists_vec_mem (hP : K.IsOrientation P) (hK : K.IsSingularManifold) {u v : V}
    (huv : u ≠ v) (h : {u, v} ∈ K.faces) : ∃ a b, ![u, v, a, b] ∈ P := by
  obtain ⟨t, ht, h₂⟩ := (hK.2.2.1 {u, v} h (Finset.card_pair huv)).exists_edge
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h₂
  exact (hP.vec_mem_or huv hab ht).elim (fun h => ⟨a, b, h⟩) fun h => ⟨b, a, h⟩

/-- The link of an edge is connected. -/
theorem IsSingularManifold.mem_of_forall_iff (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    {u v : V} (S : Set V) (hS : ∀ c d, ![u, v, c, d] ∈ P → (c ∈ S ↔ d ∈ S)) {c d c' d' : V}
    (h : ![u, v, c, d] ∈ P) (h' : ![u, v, c', d'] ∈ P) (hc : c ∈ S) : c' ∈ S := by
  have hv {c d : V} (h : ![u, v, c, d] ∈ P) : c ∈ (K.link {u, v}).vertices := by
    obtain ⟨hi, hf⟩ := hP.1 _ h
    rw [injective_vec_iff] at hi
    rw [image_vec] at hf
    refine mem_vertices_link.2 ⟨?_, mem_of_subset hf (fun x => ?_) (Finset.insert_nonempty _ _)⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  obtain ⟨hi, hf⟩ := hP.1 _ h
  rw [image_vec] at hf
  have huv : u ≠ v := hi.ne (a₁ := 0) (a₂ := 1) (by decide)
  refine (hK.2.2.1 {u, v} (mem_of_subset hf (by intro x; simp; tauto) (Finset.insert_nonempty _ _))
    (Finset.card_pair huv)).mem_of_forall_edge S ⟨c, hv h, hc⟩ (fun a b hab ha => ?_) (hv h')
  obtain rfl | hne := eq_or_ne a b
  · exact ha
  · exact (hP.vec_mem_or huv hne hab).elim (fun h => (hS a b h).1 ha) fun h => (hS b a h).2 ha

/-- **The positive orders of an oriented singular 3-manifold.** -/
theorem IsOrientation.isPositiveOrder (hP : K.IsOrientation P) (hK : K.IsSingularManifold) :
    IsPositiveOrder fun a b c d => ![a, b, c, d] ∈ P := by
  refine ⟨fun h => (hP.1 _ h).1.ne (a₁ := 0) (a₂ := 1) (by decide), fun h => ?_, fun h => ?_,
    fun {a b c d d'} h h' => ?_, fun {a b c d} h => ?_, hK.mem_of_forall_iff hP⟩
  · convert hP.comp_perm_mem h (π := Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) using 1
    funext i
    fin_cases i <;> rfl
  · convert hP.comp_perm_mem h (π := Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) using 1
    funext i
    fin_cases i <;> rfl
  · by_contra hd
    refine (hP.mem_iff_notMem_of_eq_off (hP.1 _ h).1 (hP.1 _ h).2 (hP.1 _ h').1 (hP.1 _ h').2 3 hd
      fun j hj => ?_).1 h h'
    fin_cases j <;> first | rfl | exact absurd rfl hj
  · obtain ⟨hi, hf⟩ := hP.1 _ h
    have hs (e : V) : ({a, b, c, e} : Finset V) = {e} ∪ {a, b, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    have hn := injective_vec_iff.1 hi
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [image_vec, hs] at hf
    obtain ⟨x, y, hxy, hl⟩ := hK.2.2.2 {a, b, c} (mem_of_subset hf Finset.subset_union_right
      (Finset.insert_nonempty _ _))
      (Finset.card_eq_three.2 ⟨a, b, c, by tauto, by tauto, by tauto, rfl⟩)
    have hlink (e : V) :
        e = x ∨ e = y ↔ e ∉ ({a, b, c} : Finset V) ∧ {e} ∪ {a, b, c} ∈ K.faces := by
      have h : ({e} : Finset V) ∈ (K.link {a, b, c}).faces ↔ e = x ∨ e = y := by simp [hl]
      rw [← h, ← Finset.disjoint_singleton_left]
      exact and_iff_right (Finset.singleton_nonempty e)
    obtain ⟨e, hed, he⟩ : ∃ e, e ≠ d ∧ (e = x ∨ e = y) := by
      rcases (hlink d).2 ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hf⟩ with
        rfl | rfl
      exacts [⟨y, hxy.symm, .inr rfl⟩, ⟨x, hxy, .inl rfl⟩]
    obtain ⟨hne, hef⟩ := (hlink e).1 he
    rw [← hs, ← image_vec] at hef
    have hei : Injective ![a, b, c, e] := by
      rw [injective_vec_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
      grind
    refine ⟨e, hed, ?_⟩
    convert (hP.comp_swap_mem_iff hei hef (i := 0) (j := 1) (by decide)).2
      ((hP.mem_iff_notMem_of_eq_off hi (hP.1 _ h).2 hei hef 3 hed.symm fun j hj => ?_).1 h) using 1
    · funext i
      fin_cases i <;> rfl
    · fin_cases j <;> first | rfl | exact absurd rfl hj

/-- A finite complex has finitely many ordered triangles. -/
theorem IsOrientation.finite_orderedTriangle (hP : K.IsOrientation P) (hK : K.IsSingularManifold)
    (p : V) : Finite (OrderedTriangle (fun a b c d => ![a, b, c, d] ∈ P) p) := by
  have hf := hK.finite_vertices
  refine ((hf.prod (hf.prod hf)).subset fun t ht => ?_).to_subtype
  obtain ⟨-, -, -, d, hd⟩ := ht
  have hv (i : Fin 4) : ![t.1, t.2.1, t.2.2, d] i ∈ K.vertices :=
    mem_of_subset (hP.1 _ hd).2 (Finset.singleton_subset_iff.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (Finset.singleton_nonempty _)
  exact ⟨hv 0, hv 1, hv 2⟩

/-- A positive order with the new vertex is one before, with the new vertex in the place of a vertex
of the starred simplex. -/
theorem mem_stellarOrientation_iff {s : Finset V} {w : V} (hP : ∀ t ∈ P, ∀ i, t i ≠ w)
    {t : Fin 4 → V} {i : Fin 4} (hi : t i = w) : t ∈ stellarOrientation P s w ↔
      ∃ x ∈ s, update t i x ∈ P ∧ s ⊆ Finset.univ.image (update t i x) := by
  constructor
  · rintro (⟨ht, -⟩ | ⟨t', ht', j, hs, hj, rfl⟩)
    · exact absurd hi (hP t ht i)
    · obtain rfl : i = j := by
        by_contra hij
        exact hP t' ht' i ((update_of_ne hij _ _).symm.trans hi)
      exact ⟨t' i, hj, by rwa [update_idem, update_eq_self], by rwa [update_idem, update_eq_self]⟩
  · rintro ⟨x, hx, ht, hs⟩
    exact .inr ⟨_, ht, i, hs, by rwa [update_self], by rw [update_idem, ← hi, update_eq_self]⟩

/-- **The positive orders after an edge has been starred.** -/
theorem IsOrientation.isStarring (hP : K.IsOrientation P) {u v w : V} (huv : u ≠ v)
    (h : {u, v} ∈ K.faces) (hw : w ∉ K.vertices) : IsStarring (fun a b c d => ![a, b, c, d] ∈ P)
      (fun a b c d => ![a, b, c, d] ∈ PreAbstractSimplicialComplex.stellarOrientation P {u, v} w)
      u v w := by
  have hP' (t) (ht : t ∈ P) (i) : t i ≠ w := fun e => notMem_of_notMem_vertices hw (hP.1 t ht).2
    (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩)
  have hsub (a b c d : V) : {u, v} ⊆ Finset.univ.image ![a, b, c, d] ↔
      u ∈ [a, b, c, d] ∧ v ∈ [a, b, c, d] := by
    rw [image_vec, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  have h₀ (a b c d x : V) : update ![a, b, c, d] 0 x = ![x, b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₁ (a b c d x : V) : update ![a, b, c, d] 1 x = ![a, x, c, d] := by
    funext i
    fin_cases i <;> rfl
  have hw' : w ∉ s(u, v) := fun e => notMem_of_notMem_vertices hw h (by
    rwa [Finset.mem_insert, Finset.mem_singleton, ← Sym2.mem_iff])
  refine ⟨huv, hw', fun h => hP' _ h 0 rfl, fun {a b c d} hw => ?_, fun {c d} => ?_,
    fun {c d} => ?_, fun {b c d} h => ?_⟩
  · rw [← hsub]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨t, ht, i, -, -, h⟩)
    · exact h
    · have hi (i : Fin 4) : ![a, b, c, d] i ∈ [a, b, c, d] := by fin_cases i <;> simp
      exact absurd ((congrFun h i).trans (update_self i w t) ▸ hi i) hw
  · rw [mem_stellarOrientation_iff hP' (i := 1) rfl]
    simp only [h₁, hsub, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨v, .inr rfl, h, by simp, by simp⟩⟩
    rintro ⟨x, rfl | rfl, h, -⟩
    exacts [absurd rfl ((hP.1 _ h).1.ne (a₁ := 0) (a₂ := 1) (by decide)), h]
  · rw [mem_stellarOrientation_iff hP' (i := 0) rfl]
    simp only [h₀, hsub, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨u, .inl rfl, h, by simp, by simp⟩⟩
    rintro ⟨x, rfl | rfl, h, -⟩
    exacts [h, absurd rfl ((hP.1 _ h).1.ne (a₁ := 0) (a₂ := 1) (by decide))]
  · obtain ⟨x, hx, -, hs⟩ := (mem_stellarOrientation_iff hP' (i := 0) rfl).1 h
    rw [h₀, hsub, List.mem_cons, List.mem_cons (b := x)] at hs
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact .inr (hs.2.resolve_left huv.symm)
    · exact .inl (hs.1.resolve_left fun e => huv (e.trans (Finset.mem_singleton.1 hx)))

end PreAbstractSimplicialComplex
