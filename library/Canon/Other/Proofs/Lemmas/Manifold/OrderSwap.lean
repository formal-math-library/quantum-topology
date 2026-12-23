import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Mathlib.GroupTheory.Perm.Sign

/-!
# Changing the order of the vertices of an oriented combinatorial 4-manifold

Two orders of one complex have the same simplices up to enumeration, and exchanging two vertices
that are adjacent in the order gives an ordered oriented manifold again, the signs of the
4-simplices through both being reversed.
-/

namespace Canon

universe t

variable {V : Type t} [DecidableEq V]

namespace OrderedSimplicialComplex

variable {K K' : OrderedSimplicialComplex V} {n : ℕ}

/-- The simplices of two orderings of one complex correspond by their sets of vertices. -/
noncomputable def simplexEquivOfFaces (h : K.faces = K'.faces) (n : ℕ) :
    K.Simplex n ≃ K'.Simplex n where
  toFun s := (exists_simplex (K := K') (show s.vertices ∈ K'.faces from h ▸ s.2.2)
    s.card_vertices).choose
  invFun s := (exists_simplex (K := K) (show s.vertices ∈ K.faces from h.symm ▸ s.2.2)
    s.card_vertices).choose
  left_inv s := by
    set s' := (exists_simplex (K := K') (show s.vertices ∈ K'.faces from h ▸ s.2.2)
      s.card_vertices).choose with hs'
    apply Simplex.eq_of_vertices_eq
    rw [(exists_simplex (K := K) (show s'.vertices ∈ K.faces from h.symm ▸ s'.2.2)
      s'.card_vertices).choose_spec, hs', Exists.choose_spec (exists_simplex (K := K')
        (show s.vertices ∈ K'.faces from h ▸ s.2.2) s.card_vertices)]
  right_inv s := by
    set s' := (exists_simplex (K := K) (show s.vertices ∈ K.faces from h.symm ▸ s.2.2)
      s.card_vertices).choose with hs'
    apply Simplex.eq_of_vertices_eq
    rw [(exists_simplex (K := K') (show s'.vertices ∈ K'.faces from h ▸ s'.2.2)
      s'.card_vertices).choose_spec, hs', Exists.choose_spec (exists_simplex (K := K)
        (show s.vertices ∈ K.faces from h.symm ▸ s.2.2) s.card_vertices)]

/-- Corresponding simplices have the same vertices. -/
@[simp]
theorem vertices_simplexEquivOfFaces (h : K.faces = K'.faces) (s : K.Simplex n) :
    (simplexEquivOfFaces h n s).vertices = s.vertices :=
  (exists_simplex (K := K') (show s.vertices ∈ K'.faces from h ▸ s.2.2) s.card_vertices).choose_spec

/-- Corresponding simplices have the same vertices, in the other direction. -/
@[simp]
theorem vertices_simplexEquivOfFaces_symm (h : K.faces = K'.faces) (s : K'.Simplex n) :
    ((simplexEquivOfFaces h n).symm s).vertices = s.vertices :=
  (exists_simplex (K := K) (show s.vertices ∈ K.faces from h.symm ▸ s.2.2)
    s.card_vertices).choose_spec

end OrderedSimplicialComplex

namespace OrientedCombinatorialFourManifold

variable [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- The vertex `v` is the successor of `u` in the order. -/
structure IsAdjacent (u v : V) : Prop where
  lt : M.order.lt u v
  not_between : ∀ x, M.order.lt u x → ¬ M.order.lt x v

variable {M} {u v : V}

/-- Adjacent vertices of a simplex stand at consecutive positions. -/
theorem IsAdjacent.exists_position (h : M.IsAdjacent u v) {n : ℕ} (s : M.Simplex n)
    (hu : u ∈ s.vertices) (hv : v ∈ s.vertices) :
    ∃ c : Fin n, s.1 c.castSucc = u ∧ s.1 c.succ = v := by
  let _ := M.order
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
  have mono : ∀ i j, i < j → s.1 i < s.1 j := fun i j hij => ((M.rel_iff _ _).1 (s.2.1 i j hij)).1
  have hab : a < b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · exact absurd h.lt (heq ▸ lt_irrefl _)
    · exact absurd h.lt (lt_asymm (mono b a hgt))
  have ha : a ≠ Fin.last n := fun e => absurd (e ▸ hab) (not_lt_of_ge (Fin.le_last b))
  obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 ha
  refine ⟨c, rfl, congrArg s.1 ?_⟩
  rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.1 hab) with he | hlt
  · exact he
  · exact absurd (mono _ _ hlt) (h.not_between _ (mono _ _ Fin.castSucc_lt_succ))

/-- Outside the exchanged pair the swapped order is the order. -/
theorem IsAdjacent.lt_swap_iff (h : M.IsAdjacent u v) {a b : V}
    (hab : ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)) :
    M.order.lt (Equiv.swap u v a) (Equiv.swap u v b) ↔ M.order.lt a b := by
  let _ := M.order
  obtain ⟨hlt, hbet⟩ := h
  change Equiv.swap u v a < Equiv.swap u v b ↔ a < b
  have hout : ∀ x, x ≠ u → x ≠ v → x < u ∨ v < x := fun x hxu hxv => by
    rcases lt_or_gt_of_ne hxu with hx | hx
    · exact Or.inl hx
    · rcases lt_or_gt_of_ne hxv with hx' | hx'
      · exact absurd hx' (hbet x hx)
      · exact Or.inr hx'
  by_cases hau : a = u
  · subst hau
    rw [Equiv.swap_apply_left]
    by_cases hba : b = a
    · subst hba; simp
    by_cases hbv : b = v
    · exact absurd ⟨rfl, hbv⟩ hab.1
    rw [Equiv.swap_apply_of_ne_of_ne hba hbv]
    rcases hout b hba hbv with hb | hb
    · exact iff_of_false (lt_asymm (hb.trans hlt)) (lt_asymm hb)
    · exact iff_of_true hb (hlt.trans hb)
  by_cases hav : a = v
  · subst hav
    rw [Equiv.swap_apply_right]
    by_cases hbv : b = a
    · subst hbv; simp
    by_cases hbu : b = u
    · exact absurd ⟨rfl, hbu⟩ hab.2
    rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
    rcases hout b hbu hbv with hb | hb
    · exact iff_of_false (lt_asymm hb) (lt_asymm (hb.trans hlt))
    · exact iff_of_true (hlt.trans hb) hb
  rw [Equiv.swap_apply_of_ne_of_ne hau hav]
  by_cases hbu : b = u
  · subst hbu
    rw [Equiv.swap_apply_left]
    rcases hout a hau hav with ha | ha
    · exact iff_of_true (ha.trans hlt) ha
    · exact iff_of_false (lt_asymm ha) (lt_asymm (hlt.trans ha))
  by_cases hbv : b = v
  · subst hbv
    rw [Equiv.swap_apply_right]
    rcases hout a hau hav with ha | ha
    · exact iff_of_true ha (ha.trans hlt)
    · exact iff_of_false (lt_asymm (hlt.trans ha)) (lt_asymm ha)
  rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]

section Swap

variable (M u v)

/-- The complex ordered with `u` and `v` exchanged. -/
def swapComplex : OrderedSimplicialComplex V where
  toAbstractSimplicialComplex := M.toAbstractSimplicialComplex
  rel a b := M.order.lt (Equiv.swap u v a) (Equiv.swap u v b) ∧ {a, b} ∈ M.faces
  mem_of_rel h := h.2
  rel_irrefl a h := by
    let _ := M.order
    exact lt_irrefl (Equiv.swap u v a) h.1
  rel_trans {s} hs a ha b _ c hc h₁ h₂ := by
    let _ := M.order
    have hac : Equiv.swap u v a < Equiv.swap u v c := h₁.1.trans h₂.1
    refine ⟨hac, (M.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _)⟩
    simp [Finset.insert_subset_iff, ha, hc]
  rel_or_rel {s} hs a ha b hb hne := by
    let _ := M.order
    have hmem : ∀ x ∈ s, ∀ y ∈ s, ({x, y} : Finset V) ∈ M.faces := fun x hx y hy =>
      (M.isRelLowerSet_faces hs).2 (by simp [Finset.insert_subset_iff, hx, hy])
        (Finset.insert_nonempty _ _)
    rcases lt_or_gt_of_ne ((Equiv.swap u v).injective.ne hne) with h | h
    · exact Or.inl ⟨h, hmem a ha b hb⟩
    · exact Or.inr ⟨h, hmem b hb a ha⟩

/-- The simplices of the swapped order correspond to those of the order. -/
noncomputable def swapEquiv (n : ℕ) : (M.swapComplex u v).Simplex n ≃ M.Simplex n :=
  OrderedSimplicialComplex.simplexEquivOfFaces (K := M.swapComplex u v)
    (K' := M.toOrderedSimplicialComplex) rfl n

/-- Corresponding simplices have the same vertices. -/
@[simp]
theorem vertices_swapEquiv {n : ℕ} (s' : (M.swapComplex u v).Simplex n) :
    (M.swapEquiv u v n s').vertices = s'.vertices :=
  OrderedSimplicialComplex.vertices_simplexEquivOfFaces _ _

/-- The sign of a 4-simplex in the swapped order. -/
noncomputable def swapSign (s' : (M.swapComplex u v).Simplex 4) : ℤˣ :=
  if u ∈ s'.vertices ∧ v ∈ s'.vertices then -M.sign (M.swapEquiv u v 4 s')
  else M.sign (M.swapEquiv u v 4 s')

variable {M u v}

/-- The enumeration of a simplex through both exchanged vertices in the swapped order. -/
theorem swapComplex_simplex_apply_mem {n : ℕ} {s : M.Simplex n}
    {s' : (M.swapComplex u v).Simplex n} (hv : s'.vertices = s.vertices) {c : Fin n}
    (hu : s.1 c.castSucc = u) (hw : s.1 c.succ = v) (a : Fin (n + 1)) :
    s'.1 a = s.1 (Equiv.swap c.castSucc c.succ a) := by
  have key : ∀ a, s.1 (Equiv.swap c.castSucc c.succ a) = Equiv.swap u v (s.1 a) := fun a => by
    rcases eq_or_ne a c.castSucc with rfl | h1
    · rw [Equiv.swap_apply_left, hu, Equiv.swap_apply_left, hw]
    rcases eq_or_ne a c.succ with rfl | h2
    · rw [Equiv.swap_apply_right, hw, Equiv.swap_apply_right, hu]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
      (hu ▸ s.injective.ne h1) (hw ▸ s.injective.ne h2)]
  set π := Equiv.swap c.castSucc c.succ with hπ
  have himg : Finset.univ.image (fun a => s.1 (π a)) = s.vertices := by
    ext x
    simp only [OrderedSimplicialComplex.Simplex.vertices, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨π.symm a, by rw [π.apply_symm_apply]; exact ha⟩⟩
  let t : (M.swapComplex u v).Simplex n :=
    ⟨fun a => s.1 (π a), fun i j hij =>
      ⟨by
        change M.order.lt (Equiv.swap u v (s.1 (π i))) (Equiv.swap u v (s.1 (π j)))
        erw [key, key, Equiv.swap_apply_self, Equiv.swap_apply_self]
        exact ((M.rel_iff _ _).1 (s.2.1 i j hij)).1,
      (M.isRelLowerSet_faces s.2.2).2 (by
        simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩,
      himg.symm ▸ s.2.2⟩
  have : s' = t := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (hv.trans himg.symm)
  rw [this]

/-- The enumeration of a simplex that misses one of the exchanged vertices is unchanged. -/
theorem swapComplex_simplex_apply_notMem (h : M.IsAdjacent u v) {n : ℕ} {s : M.Simplex n}
    {s' : (M.swapComplex u v).Simplex n} (hv : s'.vertices = s.vertices)
    (hn : ¬ (u ∈ s.vertices ∧ v ∈ s.vertices)) (a : Fin (n + 1)) : s'.1 a = s.1 a := by
  have hm : ∀ a, s.1 a ∈ s.vertices := fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)
  let t : (M.swapComplex u v).Simplex n :=
    ⟨s.1, fun i j hij => ⟨(h.lt_swap_iff
        ⟨fun e => hn ⟨e.1 ▸ hm i, e.2 ▸ hm j⟩, fun e => hn ⟨e.2 ▸ hm j, e.1 ▸ hm i⟩⟩).2
          ((M.rel_iff _ _).1 (s.2.1 i j hij)).1,
      ((M.rel_iff _ _).1 (s.2.1 i j hij)).2⟩, s.2.2⟩
  have : s' = t := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq hv
  rw [this]

/-- The sign with which a 4-simplex induces an orientation on a tetrahedron changes in the swapped
order exactly for tetrahedra through both exchanged vertices. -/
theorem swapSign_mul_eq (h : M.IsAdjacent u v) (s : M.Simplex 4)
    (s' : (M.swapComplex u v).Simplex 4) (hv : s'.vertices = s.vertices) (i : Fin 5) :
    ∃ i₀ : Fin 5, s.1 i₀ = s'.1 i ∧ M.swapSign u v s' * (-1) ^ (i : ℕ) =
      (if u ∈ (s'.face i).vertices ∧ v ∈ (s'.face i).vertices then -1 else 1) *
        (M.sign s * (-1) ^ (i₀ : ℕ)) := by
  have hs : M.swapEquiv u v 4 s' = s :=
    OrderedSimplicialComplex.Simplex.eq_of_vertices_eq ((vertices_swapEquiv M u v s').trans hv)
  rw [OrderedSimplicialComplex.Simplex.vertices_face, hv]
  by_cases hb : u ∈ s.vertices ∧ v ∈ s.vertices
  · obtain ⟨c, hu, hw⟩ := h.exists_position s hb.1 hb.2
    have happ := swapComplex_simplex_apply_mem hv hu hw
    refine ⟨Equiv.swap c.castSucc c.succ i, (happ i).symm, ?_⟩
    rw [swapSign, hv, if_pos hb, hs, happ i]
    by_cases h1 : i = c.castSucc ∨ i = c.succ
    · have hp : ∀ (c : Fin 4) (i : Fin 5), i = c.castSucc ∨ i = c.succ →
          (-1 : ℤˣ) ^ (i : ℕ) = -(-1) ^ ((Equiv.swap c.castSucc c.succ i : Fin 5) : ℕ) := by
        decide
      rw [if_neg, one_mul, hp c i h1]
      · simp
      · rintro ⟨hu', hw'⟩
        rcases h1 with rfl | rfl
        · rw [Equiv.swap_apply_left, hw] at hw'
          exact (Finset.mem_erase.1 hw').1 rfl
        · rw [Equiv.swap_apply_right, hu] at hu'
          exact (Finset.mem_erase.1 hu').1 rfl
    · push Not at h1
      rw [Equiv.swap_apply_of_ne_of_ne h1.1 h1.2, if_pos]
      · simp
      · exact ⟨Finset.mem_erase.2 ⟨hu ▸ s.injective.ne (Ne.symm h1.1), hb.1⟩,
          Finset.mem_erase.2 ⟨hw ▸ s.injective.ne (Ne.symm h1.2), hb.2⟩⟩
  · refine ⟨i, (swapComplex_simplex_apply_notMem h hv hb i).symm, ?_⟩
    rw [swapSign, hv, if_neg hb, hs, if_neg fun e => hb
      ⟨Finset.mem_of_mem_erase e.1, Finset.mem_of_mem_erase e.2⟩, one_mul]

/-- The manifold ordered with two adjacent vertices exchanged. -/
noncomputable def swap (h : M.IsAdjacent u v) : OrientedCombinatorialFourManifold V where
  toOrderedSimplicialComplex := M.swapComplex u v
  order := @LinearOrder.lift' V V M.order (Equiv.swap u v) (Equiv.swap u v).injective
  rel_iff _ _ := Iff.rfl
  isCombinatorialFourManifold := M.isCombinatorialFourManifold
  sign := M.swapSign u v
  sign_coherent t t' i j hne hface := by
    set e := M.swapEquiv u v 4
    obtain ⟨i₀, hi, hei⟩ := swapSign_mul_eq h (e t) t (vertices_swapEquiv M u v t).symm i
    obtain ⟨j₀, hj, hej⟩ := swapSign_mul_eq h (e t') t' (vertices_swapEquiv M u v t').symm j
    have hf : (e t).face i₀ = (e t').face j₀ := by
      apply OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      have := congrArg OrderedSimplicialComplex.Simplex.vertices hface
      simp only [OrderedSimplicialComplex.Simplex.vertices_face] at this ⊢
      rw [hi, hj, vertices_swapEquiv M u v t, vertices_swapEquiv M u v t']
      exact this
    rw [hei, hej, ← hface, M.sign_coherent (e t) (e t') i₀ j₀ (e.injective.ne hne) hf]
    simp

/-- A 4-simplex in the exchanged order is a permutation of the one in the order, and its sign
changes by the sign of the permutation. -/
theorem swap_sign_eq (h : M.IsAdjacent u v) (s' : (M.swap h).Simplex 4) :
    ∃ π : Equiv.Perm (Fin 5), (∀ i, s'.1 i = (M.swapEquiv u v 4 s').1 (π i)) ∧
      M.sign (M.swapEquiv u v 4 s') * Equiv.Perm.sign π = (M.swap h).sign s' := by
  have hv := (vertices_swapEquiv M u v s').symm
  change ∃ π : Equiv.Perm (Fin 5), _ ∧ _ = M.swapSign u v s'
  unfold swapSign
  by_cases hb : u ∈ (M.swapEquiv u v 4 s').vertices ∧ v ∈ (M.swapEquiv u v 4 s').vertices
  · obtain ⟨c, hu, hw⟩ := h.exists_position _ hb.1 hb.2
    refine ⟨Equiv.swap c.castSucc c.succ, swapComplex_simplex_apply_mem hv hu hw, ?_⟩
    erw [hv, if_pos hb]
    rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne, mul_neg, mul_one]
  · refine ⟨1, swapComplex_simplex_apply_notMem h hv hb, ?_⟩
    erw [hv, if_neg hb]
    simp

end Swap

/-- An ordered oriented manifold is determined by its faces, its order and its signs. -/
theorem eq_of_order {M' : OrientedCombinatorialFourManifold V} (hfaces : M'.faces = M.faces)
    (hlt : ∀ a b, M'.order.lt a b ↔ M.order.lt a b)
    (hsign : ∀ (s : M.Simplex 4) (s' : M'.Simplex 4), s'.1 = s.1 → M'.sign s' = M.sign s) :
    M' = M := by
  have hrel : M'.rel = M.rel := funext fun a => funext fun b => propext <| by
    rw [M'.rel_iff, M.rel_iff, hlt, hfaces]
  have horder : M'.order = M.order := LinearOrder.ext fun a b => by
    let o := M.order
    let o' := M'.order
    change o'.le a b ↔ o.le a b
    rw [← @not_lt _ o' b a, ← @not_lt _ o b a]
    exact not_congr (hlt b a)
  obtain ⟨⟨K, r, _, _, _, _⟩, o, _, _, σ, _⟩ := M
  obtain ⟨⟨K', r', _, _, _, _⟩, o', _, _, σ', _⟩ := M'
  obtain rfl : K' = K := AbstractSimplicialComplex.ext hfaces
  obtain rfl : r' = r := hrel
  obtain rfl : o' = o := horder
  obtain rfl : σ' = σ := funext fun s => hsign s s rfl
  rfl

/-- If two orders differ, some pair of vertices adjacent in the first is inverted in the second. -/
theorem exists_adjacent_inverted (M' : OrientedCombinatorialFourManifold V)
    (hne : (Finset.univ.filter fun p : V × V =>
      M.order.lt p.1 p.2 ∧ M'.order.lt p.2 p.1).Nonempty) :
    ∃ a b, M'.order.lt b a ∧ M.IsAdjacent a b := by
  classical
  obtain ⟨⟨a, b⟩, hmem, hmin⟩ := Finset.exists_min_image _
    (fun p : V × V => (Finset.univ.filter fun z => M.order.lt p.1 z ∧ M.order.lt z p.2).card) hne
  obtain ⟨-, hab, hba⟩ := Finset.mem_filter.1 hmem
  refine ⟨a, b, hba, hab, fun z haz hzb => ?_⟩
  have shrink : ∀ p : V × V, M.order.lt p.1 p.2 → M'.order.lt p.2 p.1 →
      (∀ w, M.order.lt p.1 w → M.order.lt w p.2 → M.order.lt a w ∧ M.order.lt w b) →
      ¬ M.order.lt p.1 z ∨ ¬ M.order.lt z p.2 → False := fun p h1 h2 hsub hz => by
    refine (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨z, ?_, ?_⟩)).not_ge
      (hmin p (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
    · intro w hw
      obtain ⟨-, hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub w hw1 hw2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haz, hzb⟩
    · exact fun hw => hz.elim (fun h => h (Finset.mem_filter.1 hw).2.1)
        fun h => h (Finset.mem_filter.1 hw).2.2
  let o := M.order
  have hza : z ≠ a := (ne_of_lt haz).symm
  rcases (let _ := M'.order; lt_or_gt_of_ne hza) with h' | h'
  · exact shrink (a, z) haz h' (fun w h1 h2 => ⟨h1, lt_trans h2 hzb⟩) (Or.inr (lt_irrefl z))
  · exact shrink (z, b) hzb (let _ := M'.order; lt_trans hba h')
      (fun w h1 h2 => ⟨lt_trans haz h1, h2⟩) (Or.inl (lt_irrefl z))

end OrientedCombinatorialFourManifold

end Canon
