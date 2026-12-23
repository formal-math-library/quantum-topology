/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.RenameAll
import Canon.Lemmas.StateSum.FlipInvariance
import Canon.Lemmas.StateSum.FlipTwoThree
import Canon.Lemmas.StateSum.FlipOneFour

/-!
# Elementary moves of manifolds with boundary

The positional sum on the deletion of the apex `q` of a completed manifold with boundary, with
state weights on the boundary triangles, under flips away from `q`.  The five vertices of a flip
may be in any position and may lie on the boundary: the move is brought into standard position
by a renaming that the two complexes share.

* `StateSum.symmEdgeWeights`: the weights of the edges read in either direction.
* `StateSum.LabelModel.positionalSum_flip_two_three`, `positionalSum_flip_one_four`: the moves.
* `StateSum.LabelModel.normalized_positionalSum_flip`: the normalised sum is unchanged by every
  flip of five vertices away from `q`.
* `StateSum.LabelModel.normalized_positionalSum_stellarSubdivision`: and by stellar subdivision
  of a simplex that spans no face with `q`.
-/

open PreAbstractSimplicialComplex

universe u v w x

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {s t f : Finset V}
  {q : V}

/-- A flip away from `q` keeps the faces through `q`. -/
theorem Flippable.mem_flip_iff_of_mem (h : K.Flippable s t) (hq : q ∉ s ∪ t) (hf : q ∈ f) :
    f ∈ K.flip s t ↔ f ∈ K := by
  rw [mem_flip]
  constructor
  · rintro ⟨-, hK | hst⟩
    · exact hK
    · exact absurd (hst.2 hf) hq
  · exact fun hK => ⟨fun hs => hq (h.subset_union_of_mem hK hs hf), Or.inl hK⟩

/-- The vertices of a flip are vertices of the complex or of the two simplices. -/
theorem vertices_flip_subset :
    (K.flip s t).vertices ⊆ K.vertices ∪ (s : Set V) ∪ (t : Set V) := by
  rintro v ⟨-, hv | hv⟩
  · exact Or.inl (Or.inl hv)
  · rcases Finset.mem_union.1 (hv.2 (Finset.mem_singleton_self v)) with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end PreAbstractSimplicialComplex

namespace StateSum

section Symm

variable {k J V : Type*} [LinearOrder V]

/-- The weights of the edges read in either direction, a reversed edge carrying the dual label. -/
def symmEdgeWeights (star : J ≃ J) (de : V → V → J → k) (x y : V) (j : J) : k :=
  if x < y then de x y j else de y x (star.symm j)

/-- Reading an edge backwards with the dual label gives the same weight. -/
theorem symmEdgeWeights_symm (star : J ≃ J) (hstar : ∀ j, star (star j) = j)
    (de : V → V → J → k) (x y : V) (hxy : x ≠ y) (j : J) :
    symmEdgeWeights star de y x (star j) = symmEdgeWeights star de x y j := by
  unfold symmEdgeWeights
  rcases hxy.lt_or_gt with h | h
  · rw [if_pos h, if_neg (lt_asymm h), Equiv.symm_apply_apply]
  · rw [if_pos h, if_neg (lt_asymm h), (Equiv.symm_apply_eq star).2 (hstar j).symm]

/-- On an increasing pair the weights are the given ones. -/
theorem symmEdgeWeights_of_lt (star : J ≃ J) (de : V → V → J → k) {x y : V} (h : x < y) :
    symmEdgeWeights star de x y = de x y :=
  funext fun _ => if_pos h

end Symm

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  {M : LabelModel.{u, v, w, x} k J I₀} {K : PreAbstractSimplicialComplex ℕ}
  {P : Set (Fin 4 → ℕ)} {q : ℕ} {s t : Finset ℕ} {de : ℕ → ℕ → J → k}
  {wt : ℕ → ℕ → ℕ → I₀ → k}

open Classical in
/-- State weights of the boundary triangles as weights that ignore the labels. -/
noncomputable def boundaryWeights (G : Set (ℕ × ℕ × ℕ)) (wt : ℕ → ℕ → ℕ → I₀ → k) :
    FaceWeights k J I₀ ℕ :=
  fun x y z _ _ _ i => if ({x, y, z} : Finset ℕ) ∈ coneFaces G then wt x y z i else 1

omit [Fintype I₀] in
/-- If the state weights are trivial off the cone, the sum is the positional sum. -/
theorem faceSum_boundaryWeights {gp gn : TetWeights k J I₀} (hP : K.IsOrientation P)
    {de' : ℕ → ℕ → J → k}
    (hde : ∀ e : (K.deletion q).OrdEdge, de' e.1.1 e.1.2 = de e.1.1 e.1.2)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1) :
    faceSum gp gn de' (boundaryWeights (coneTriples P q) wt) (K.deletion q) P =
      positionalSum gp gn ∅ de wt (K.deletion q) P := by
  rw [← faceSum_of_states]
  refine faceSum_congr gp gn hde (fun t => ?_) fun _ => Iff.rfl
  funext a b c i
  unfold boundaryWeights
  split_ifs with h
  · rfl
  · rw [hwt _ _ _ t.2.1 t.2.2.1 fun hm =>
      h (mem_coneFaces_of_isConeTriangle ((isConeTriangle_iff hP t).2 hm))]

/-- Two oriented complexes that agree at `q` have the same cone at `q`. -/
theorem coneTriples_flipOrientation (hP : K.IsOrientation P) (hfl : K.Flippable s t)
    (hcard : s.card + t.card = 5) (hq : q ∉ s ∪ t) :
    coneTriples (flipOrientation P s t) q = coneTriples P q := by
  ext r
  exact hP.mem_flipOrientation_iff_of_mem hfl hcard hq
    (mem_image_univ_iff.2 ⟨0, rfl⟩)

/-- A flip away from `q` after a common standardizing renaming: it suffices that the flip in
standard position multiplies the sum by `c`, for all boundary weights that are trivial off the
cone. -/
theorem positionalSum_flip_of_standard (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hfl : K.Flippable s t)
    (hcard : s.card + t.card = 5) (hq : q ∉ s ∪ t)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    {u : Fin 5 → ℕ} (hu : Function.Injective u) (him : Finset.univ.image u = s ∪ t) {c : k}
    (hstd : ∀ (de' : ℕ → ℕ → J → k) (β' : FaceWeights k J I₀ ℕ),
      (∀ i j : Fin 5, de' i j = symmEdgeWeights D.star de (u i) (u j)) →
      (∀ a b d : ℕ, s.image (standardize u) ⊆ {a, b, d} ∨
        t.image (standardize u) ⊆ {a, b, d} → β' a b d = fun _ _ _ _ => 1) →
      faceSum M.gp M.gn de' β'
          (((K.map (standardize u)).deletion (standardize u q)).flip (s.image (standardize u))
            (t.image (standardize u))) ((standardize u ∘ ·) '' flipOrientation P s t) =
        c * faceSum M.gp M.gn de' β' ((K.map (standardize u)).deletion (standardize u q))
          ((standardize u ∘ ·) '' P)) :
    positionalSum M.gp M.gn ∅ de wt ((K.flip s t).deletion q) (flipOrientation P s t) =
      c * positionalSum M.gp M.gn ∅ de wt (K.deletion q) P := by
  set f := standardize u with hfdef
  have hf : Function.Injective f := standardize_injective
  let U : Set ℕ := insert q (K.vertices ∪ (s : Set ℕ) ∪ (t : Set ℕ))
  have hU : U.Finite :=
    (((finite_vertices hK.1).union s.finite_toSet).union t.finite_toSet).insert q
  have hKU : K.vertices ⊆ U := fun x hx => Or.inr (Or.inl (Or.inl hx))
  have hLU : (K.flip s t).vertices ⊆ U := fun x hx => Or.inr (vertices_flip_subset hx)
  have hL := hK.flip hfl hcard
  have hPL := hP.flip hfl hcard
  have hG := coneTriples_flipOrientation hP hfl hcard hq
  let S := symmEdgeWeights D.star de
  let de' : ℕ → ℕ → J → k := fun a b =>
    S (Function.invFunOn f U a) (Function.invFunOn f U b)
  have hinv : ∀ x ∈ U, Function.invFunOn f U (f x) = x := fun x hx =>
    hf.injOn.leftInvOn_invFunOn hx
  let β := boundaryWeights (J := J) (coneTriples P q) wt
  obtain ⟨β', hβ', hsum⟩ := exists_faceWeights_map D hU hf.injOn (q := q) (Set.mem_insert _ _)
    (S := S) (fun x y hxy j => symmEdgeWeights_symm D.star hstar de x y hxy j) (de' := de')
    (fun x hx y hy => by simp only [de', hinv x hx, hinv y hy]) (coneTriples P q)
    (fun p hp => by
      obtain ⟨h1, h2, h3, -⟩ := mem_vertices_of_isConeTriangle hP (Or.inl hp)
      exact ⟨hKU h1, hKU h2, hKU h3⟩)
    β (fun x y z h => by funext a b d i; exact if_neg h)
  have hedge : ∀ {L : PreAbstractSimplicialComplex ℕ} (e : L.OrdEdge),
      S e.1.1 e.1.2 = de e.1.1 e.1.2 := fun e => symmEdgeWeights_of_lt _ _ e.2.1
  have hwtL : ∀ x y z, x < y → y < z →
      insert q ({x, y, z} : Finset ℕ) ∉ (K.flip s t).faces → wt x y z = fun _ => 1 :=
    fun x y z hxy hyz h => hwt x y z hxy hyz fun h' =>
      h ((hfl.mem_flip_iff_of_mem hq (Finset.mem_insert_self _ _)).2 h')
  rw [← faceSum_boundaryWeights hP (fun e => hedge e) hwt,
    ← faceSum_boundaryWeights hPL (fun e => hedge e) hwtL, hG,
    ← hsum K P hK hP hKU rfl, ← hsum _ _ hL hPL hLU hG]
  have hq' : f q ∉ s.image f ∪ t.image f := by
    rw [← Finset.image_union, hf.mem_finset_image]
    exact hq
  simp only [flip_map hf.injOn, deletion_flip hq']
  refine hstd de' β' (fun i j => ?_) fun a b d h => hβ' a b d fun hm => ?_
  · have hui : ∀ i, u i ∈ U := fun i => by
      have : u i ∈ s ∪ t := him ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    rw [← standardize_apply hu i, ← standardize_apply hu j]
    rw [← hfdef]
    simp only [de', hinv _ (hui i), hinv _ (hui j), S]
  · rw [← coneTriples_image hP hf.injOn hKU (Set.mem_insert _ _)] at hm
    have hmem := insert_mem_of_mem_coneFaces (hP.map_of_injOn hf.injOn) hm
    have hfl' : (K.map f).Flippable (s.image f) (t.image f) := hfl.map hf.injOn
    rcases h with h | h
    · exact hq' (hfl'.subset_union_of_mem hmem (h.trans (Finset.subset_insert _ _))
        (Finset.mem_insert_self _ _))
    · exact hfl'.not_subset_of_mem hmem (h.trans (Finset.subset_insert _ _))

variable [Fintype J]

/-- **A move of type 2-3 away from the cone, in any position**, keeps the positional sum. -/
theorem positionalSum_flip_two_three (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hfl : K.Flippable s t)
    (hs : s.card = 3) (ht : t.card = 2) (hq : q ∉ s ∪ t)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    (h23 : ∀ u : Fin 5 → ℕ, Function.Injective u → Finset.univ.image u = s ∪ t →
      t = {u 1, u 3} → IsTwoThreeOn (fun i j => symmEdgeWeights D.star de (u i) (u j)) M.gp) :
    positionalSum M.gp M.gn ∅ de wt ((K.flip s t).deletion q) (flipOrientation P s t) =
      positionalSum M.gp M.gn ∅ de wt (K.deletion q) P := by
  have hcard : s.card + t.card = 5 := by omega
  obtain ⟨u, hu, him, hsu, htu, hpos⟩ := exists_listing_two_three hP hfl hs ht
  have h1 : u 1 ∈ t := by rw [htu]; simp
  have h3 : u 3 ∈ t := by rw [htu]; simp
  have h0 : u 0 ∈ s := by rw [hsu]; simp
  have h2 : u 2 ∈ s := by rw [hsu]; simp
  have h4 : u 4 ∈ s := by rw [hsu]; simp
  obtain ⟨hK', hfl', hout, hold, hnew⟩ := standardize_flip_data hK hP hfl hcard hu him h1 hpos
  have hsi : s.image (standardize u) =
      {((0 : Fin 5) : ℕ), ((2 : Fin 5) : ℕ), ((4 : Fin 5) : ℕ)} := by
    rw [hsu]
    simp [Finset.image_insert, standardize_apply hu]
  have hti : t.image (standardize u) = {((1 : Fin 5) : ℕ), ((3 : Fin 5) : ℕ)} := by
    rw [htu]
    simp [Finset.image_insert, standardize_apply hu]
  have hq' : standardize u q ∉ s.image (standardize u) ∪ t.image (standardize u) := by
    rw [← Finset.image_union, standardize_injective.mem_finset_image]
    exact hq
  rw [positionalSum_flip_of_standard D hstar hK hP hfl hcard hq hwt hu him (c := 1) ?_, one_mul]
  intro de' β' hde' hβ'
  rw [hsi, hti] at hfl' hout hβ' hq' ⊢
  rw [one_mul]
  refine faceSum_flip_two_three (finite_faces_deletion hK'.1) Fin.val_strictMono ?_ ?_
    (hfl'.deletion hq') hout
    (by convert (hold 1 h1).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hold 3 h3).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 4 h4).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 2 h2).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 0 h0).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
  · simp only [hde']
    exact h23 u hu him htu
  · intro a b d h
    refine hβ' _ _ _ (h.imp (fun h => ?_) fun h => ?_) <;>
      simpa [Finset.image_insert] using Finset.image_subset_image (f := Fin.val) h

/-- **A move of type 1-4 away from the cone, in any position**, multiplies the positional sum by
the factor of the identity. -/
theorem positionalSum_flip_one_four (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hfl : K.Flippable s t)
    (hs : s.card = 4) (ht : t.card = 1) (hq : q ∉ s ∪ t)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    {c : k}
    (h14 : ∀ u : Fin 5 → ℕ, Function.Injective u → Finset.univ.image u = s ∪ t →
      t = {u 1} → IsOneFourOn (fun i j => symmEdgeWeights D.star de (u i) (u j)) M.gp M.gn c) :
    positionalSum M.gp M.gn ∅ de wt ((K.flip s t).deletion q) (flipOrientation P s t) =
      c * positionalSum M.gp M.gn ∅ de wt (K.deletion q) P := by
  have hcard : s.card + t.card = 5 := by omega
  obtain ⟨u, hu, him, hsu, htu, hpos⟩ := exists_listing_one_four hP hfl hs ht
  have h1 : u 1 ∈ t := by rw [htu]; simp
  have h0 : u 0 ∈ s := by rw [hsu]; simp
  have h2 : u 2 ∈ s := by rw [hsu]; simp
  have h3 : u 3 ∈ s := by rw [hsu]; simp
  have h4 : u 4 ∈ s := by rw [hsu]; simp
  obtain ⟨hK', hfl', hout, hold, hnew⟩ := standardize_flip_data hK hP hfl hcard hu him h1 hpos
  have hsi : s.image (standardize u) =
      {((0 : Fin 5) : ℕ), ((2 : Fin 5) : ℕ), ((3 : Fin 5) : ℕ), ((4 : Fin 5) : ℕ)} := by
    rw [hsu]
    simp [Finset.image_insert, standardize_apply hu]
  have hti : t.image (standardize u) = {((1 : Fin 5) : ℕ)} := by
    rw [htu]
    simp [standardize_apply hu]
  have hq' : standardize u q ∉ s.image (standardize u) ∪ t.image (standardize u) := by
    rw [← Finset.image_union, standardize_injective.mem_finset_image]
    exact hq
  refine positionalSum_flip_of_standard D hstar hK hP hfl hcard hq hwt hu him ?_
  intro de' β' hde' hβ'
  rw [hsi, hti] at hfl' hout hβ' hq' ⊢
  refine faceSum_flip_one_four (finite_faces_deletion hK'.1) Fin.val_strictMono ?_ ?_
    (hfl'.deletion hq') (fun σ hσs hσt => hout σ hσs fun h => hσt (Finset.singleton_subset_iff.1 h))
    (by convert (hold 1 h1).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 4 h4).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 2 h2).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by convert (hnew 0 h0).2 (by decide) using 1; funext m; fin_cases m <;> rfl)
    (by
      intro hmem
      have : (fun m : Fin 4 => (((3 : Fin 5).succAbove m : Fin 5) : ℕ)) ∈
          (fun v => standardize u ∘ v) '' flipOrientation P s t := by
        convert hmem using 1
        funext m
        fin_cases m <;> rfl
      exact absurd ((hnew 3 h3).1 this) (by decide))
  · simp only [hde']
    exact h14 u hu him htu
  · intro a b d h
    refine hβ' _ _ _ (Or.inr ?_)
    simpa [Finset.image_insert] using
      Finset.image_subset_image (f := Fin.val) (Finset.singleton_subset_iff.2 h)

/-- The edge weights satisfy the move identities on a set of five vertices: the identity of the
type 2-3 move in every listing whose middle edge is exchanged with its triangle, and that of
the type 1-4 move with the factor `c` in every listing. -/
def HasMoveIdentities (M : LabelModel.{u, v, w, x} k J I₀) (star : J ≃ J) (de : ℕ → ℕ → J → k)
    (c : k) (s t : Finset ℕ) : Prop :=
  ∀ u : Fin 5 → ℕ, Function.Injective u → Finset.univ.image u = s ∪ t →
    ((s = {u 1, u 3} ∨ t = {u 1, u 3}) →
        IsTwoThreeOn (fun i j => symmEdgeWeights star de (u i) (u j)) M.gp) ∧
      ((s = {u 1} ∨ t = {u 1}) →
        IsOneFourOn (fun i j => symmEdgeWeights star de (u i) (u j)) M.gp M.gn c)

/-- **Invariance under the elementary moves away from the cone.**  The positional sum divided by
`c` to the number of vertices does not change under a flip of five vertices that avoids `q`. -/
theorem normalized_positionalSum_flip (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hfl : K.Flippable s t)
    (hcard : s.card + t.card = 5) (hq : q ∉ s ∪ t)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    {c : k} (hc : c ≠ 0) (h : M.HasMoveIdentities D.star de c s t) :
    c⁻¹ ^ (K.flip s t).vertices.ncard *
        positionalSum M.gp M.gn ∅ de wt ((K.flip s t).deletion q) (flipOrientation P s t) =
      c⁻¹ ^ K.vertices.ncard * positionalSum M.gp M.gn ∅ de wt (K.deletion q) P := by
  have hspos : 0 < s.card := Finset.card_pos.2 (nonempty_of_mem hfl.mem)
  have htpos : 0 < t.card := Finset.card_pos.2 hfl.nonempty
  have hK' := hK.flip hfl hcard
  have hP' := hP.flip hfl hcard
  have hq' : q ∉ t ∪ s := by rwa [Finset.union_comm]
  have hwt' : ∀ x y z, x < y → y < z →
      insert q ({x, y, z} : Finset ℕ) ∉ (K.flip s t).faces → wt x y z = fun _ => 1 :=
    fun x y z hxy hyz h => hwt x y z hxy hyz fun h' =>
      h ((hfl.mem_flip_iff_of_mem hq (Finset.mem_insert_self _ _)).2 h')
  have hback : flipOrientation (flipOrientation P s t) t s = P :=
    hP.flipOrientation_flipOrientation hfl hcard
  have hu : ∀ u : Fin 5 → ℕ, Finset.univ.image u = t ∪ s → Finset.univ.image u = s ∪ t :=
    fun u hu => hu.trans (Finset.union_comm t s)
  have hsc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hsc with hs | hs | hs | hs
  · have e := positionalSum_flip_one_four D hstar hK' hP' hfl.symm (by omega) hs hq' hwt'
      (c := c) (fun u h1 h2 h3 => (h u h1 (hu u h2)).2 (Or.inl h3))
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
    have hv := hfl.symm.vertices_flip_singleton (by omega)
    have ha : a ∉ (K.flip {a} t).vertices := fun ha => hfl.symm.not_mem ha
    simp only [hfl.flip_flip, hback] at e hv
    rw [hv, Set.ncard_insert_of_notMem ha (finite_vertices hK'.1), e, pow_succ]
    field_simp
  · have e := positionalSum_flip_two_three D hstar hK' hP' hfl.symm (by omega) hs hq' hwt'
      (fun u h1 h2 h3 => (h u h1 (hu u h2)).1 (Or.inl h3))
    simp only [hfl.flip_flip, hback] at e
    rw [hfl.vertices_flip (by omega) (by omega), e]
  · rw [hfl.vertices_flip (by omega) (by omega),
      positionalSum_flip_two_three D hstar hK hP hfl hs (by omega) hq hwt
        fun u h1 h2 h3 => (h u h1 h2).1 (Or.inr h3)]
  · have e := positionalSum_flip_one_four D hstar hK hP hfl hs (by omega) hq hwt
      (c := c) (fun u h1 h2 h3 => (h u h1 h2).2 (Or.inr h3))
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by omega)
    have ha : a ∉ K.vertices := fun ha => hfl.not_mem ha
    rw [hfl.vertices_flip_singleton (by omega),
      Set.ncard_insert_of_notMem ha (finite_vertices hK.1), e, pow_succ]
    field_simp

/-- Along a chain of flips adapted to a simplex `e` that spans no face with `q` and a new vertex
`a`, the normalised positional sum is unchanged, if the move identities hold on the five vertices
`insert a T` for the tetrahedra `T` at `e`. -/
theorem exists_orientation_stellarChain (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    {c : k} (hc : c ≠ 0) {e : Finset ℕ} {a : ℕ} (haq : a ≠ q)
    {L L' : PreAbstractSimplicialComplex ℕ} (hch : StellarChain e a L L') :
    ∀ {P : Set (Fin 4 → ℕ)}, L.IsSingularManifold → L.IsOrientation P →
      insert q e ∉ L.faces →
      (∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ L.faces →
        wt x y z = fun _ => 1) →
      (∀ f ∈ L.faces, a ∉ f → f ∈ K.faces) →
      (∀ s t : Finset ℕ, (∃ T ∈ K.faces, T.card = 4 ∧ e ⊆ T ∧ s ∪ t = insert a T) →
        M.HasMoveIdentities D.star de c s t) →
      ∃ P', L'.IsOrientation P' ∧ flipOrientation P e {a} ⊆ P' ∧
        c⁻¹ ^ L'.vertices.ncard * positionalSum M.gp M.gn ∅ de wt (L'.deletion q) P' =
          c⁻¹ ^ L.vertices.ncard * positionalSum M.gp M.gn ∅ de wt (L.deletion q) P := by
  have key : ∀ {L : PreAbstractSimplicialComplex ℕ} {s t : Finset ℕ}, L.Flippable s t → e ⊆ s →
      a ∈ t → s.card + t.card = 5 → insert q e ∉ L.faces →
      (∀ f ∈ L.faces, a ∉ f → f ∈ K.faces) →
      q ∉ s ∪ t ∧ ∃ T ∈ K.faces, T.card = 4 ∧ e ⊆ T ∧ s ∪ t = insert a T := by
    intro L s t h he ha hcard hqe hsub
    have has : a ∉ s := fun h' => Finset.disjoint_left.1 h.disjoint h' ha
    have hT : (s ∪ t).erase a ∈ L := h.erase_mem ha
    have hst : s ⊆ (s ∪ t).erase a := fun x hx =>
      Finset.mem_erase.2 ⟨fun h' => has (h' ▸ hx), Finset.mem_union_left _ hx⟩
    refine ⟨fun hq => hqe (mem_faces_of_subset hT ?_ ⟨q, Finset.mem_insert_self _ _⟩),
      (s ∪ t).erase a, hsub _ hT (Finset.notMem_erase _ _), ?_, he.trans hst,
      (Finset.insert_erase (Finset.mem_union_right _ ha)).symm⟩
    · exact Finset.insert_subset (Finset.mem_erase.2 ⟨haq.symm, hq⟩) (he.trans hst)
    · rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha),
        Finset.card_union_of_disjoint h.disjoint, hcard]
  induction hch with
  | @last L₀ t₀ h ha hcard =>
    intro P hL hP hqe hwt hsub hid
    obtain ⟨hq, hT⟩ := key h (Finset.Subset.refl _) ha hcard hqe hsub
    exact ⟨_, hP.flip h hcard, flipOrientation_mono_right (Finset.singleton_subset_iff.2 ha),
      normalized_positionalSum_flip D hstar hL hP h hcard hq hwt hc (hid _ _ hT)⟩
  | @step L₀ L₂ s₀ t₀ h he ha hcard hc' ih =>
    intro P hL hP hqe hwt hsub hid
    obtain ⟨hq, hT⟩ := key h he ha hcard hqe hsub
    have hiff := fun {f : Finset ℕ} (hf : q ∈ f) => h.mem_flip_iff_of_mem hq hf
    obtain ⟨P', h1, h2, h3⟩ := ih (hL.flip h hcard) (hP.flip h hcard)
      (fun h' => hqe ((hiff (Finset.mem_insert_self _ _)).1 h'))
      (fun x y z hxy hyz h' => hwt x y z hxy hyz fun h'' =>
        h' ((hiff (Finset.mem_insert_self _ _)).2 h''))
      (fun f hf haf => hsub f (by
        rcases hf.2 with hf' | ⟨hne, hsubf⟩
        · exact hf'
        · exact h.mem_of_subset_union hne hsubf fun htf => haf (htf ha)) haf) hid
    exact ⟨P', h1, (flipOrientation_singleton_subset he ha).trans h2,
      h3.trans (normalized_positionalSum_flip D hstar hL hP h hcard hq hwt hc (hid _ _ hT))⟩

/-- **Invariance under stellar subdivision away from the cone.**  The normalised positional sum
is unchanged by the stellar subdivision, with a new vertex `a`, of a simplex `e` that spans no
face with `q`. -/
theorem normalized_positionalSum_stellarSubdivision (D : M.SwapData)
    (hstar : ∀ j, D.star (D.star j) = j) (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    {e : Finset ℕ} (he : e ∈ K.faces) (h2 : 2 ≤ e.card) (hqe : insert q e ∉ K.faces) {a : ℕ}
    (ha : a ∉ K.vertices) (haq : a ≠ q)
    (hwt : ∀ x y z, x < y → y < z → insert q ({x, y, z} : Finset ℕ) ∉ K.faces →
      wt x y z = fun _ => 1)
    {c : k} (hc : c ≠ 0)
    (hid : ∀ s t : Finset ℕ, (∃ T ∈ K.faces, T.card = 4 ∧ e ⊆ T ∧ s ∪ t = insert a T) →
      M.HasMoveIdentities D.star de c s t) :
    c⁻¹ ^ (K.stellarSubdivisionB e a).vertices.ncard *
        positionalSum M.gp M.gn ∅ de wt ((K.stellarSubdivisionB e a).deletion q)
          (stellarOrientation P e a) =
      c⁻¹ ^ K.vertices.ncard * positionalSum M.gp M.gn ∅ de wt (K.deletion q) P := by
  obtain ⟨P', h1, h3, heq⟩ := exists_orientation_stellarChain (K := K) D hstar hc haq
    (hK.stellarChain he h2 ha) hK hP hqe hwt (fun f hf _ => hf) hid
  have hst := hP.stellarOrientation_of_two_le hK he h2 ha
  rw [stellarOrientation_eq_flipOrientation (fun v hv => (hP.1 v hv).1)
    fun v hv => notMem_of_notMem_vertices ha (hP.1 v hv).2] at hst ⊢
  rwa [hst.eq_of_subset h1 h3]

end LabelModel

end StateSum
