import Canon.Lemmas.Links3.SimplicialComplex.Exchange
import Canon.Topology.PiecewiseLinear.Bistellar
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Stellar and bistellar equivalence in single steps

Two finite complexes are stellar equivalent when stellar exchanges and permutations of the vertices
lead from one to the other. They are bistellar equivalent in dimension `n` when this holds with the
bistellar moves of dimension `n` in the place of the exchanges.

## Main results

* `Published3.stellarEquivalent_iff_exchanges`: stellar equivalence.
* `Published3.bistellarEquivalent_iff_steps`: bistellar equivalence.
-/

open PreAbstractSimplicialComplex Relation

namespace Published3

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V}

omit [DecidableEq V] in
/-- A finite complex has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite :=
  (hK.biUnion fun t _ => t.finite_toSet).subset fun _ hv =>
    let ⟨_, hs, hv⟩ := mem_vertices_iff.1 hv
    Set.mem_biUnion hs hv

/-- Renaming every vertex to itself changes nothing. -/
theorem map_refl : K.map (Equiv.refl V) = K :=
  PreAbstractSimplicialComplex.ext (by simp [PreAbstractSimplicialComplex.map])

/-- Renaming the vertices twice. -/
theorem map_map (f g : V → V) : (K.map f).map g = K.map (g ∘ f) :=
  PreAbstractSimplicialComplex.ext (by
    simp [PreAbstractSimplicialComplex.map, Set.image_image, Finset.image_image])

/-- Only the new names of the vertices matter. -/
theorem map_congr {f g : V → V} (h : Set.EqOn f g K.vertices) : K.map f = K.map g :=
  PreAbstractSimplicialComplex.ext <| Set.image_congr fun s hs =>
    Finset.image_congr fun _ hv => h (mem_vertices_iff.2 ⟨s, hs, hv⟩)

/-- The vertices of the complex with renamed vertices. -/
theorem vertices_map (f : V → V) : (K.map f).vertices = f '' K.vertices := by
  ext v
  rw [mem_vertices_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨w, mem_vertices_iff.2 ⟨s, hs, hw⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hw⟩ := mem_vertices_iff.1 hw
    exact ⟨_, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem f hw⟩

/-! ### Renaming by subdivisions at vertices -/

/-- The subdivision at a vertex `v` with the new vertex `a` renames `v` to `a`. -/
theorem stellarSubdivisionB_singleton (v : V) {a : V} (ha : a ∉ K.vertices) :
    K.stellarSubdivisionB {v} a = K.map (Function.update id v a) := by
  have hm (s : Finset V) (hs : v ∉ s) : s.image (Function.update id v a) = s :=
    (Finset.image_congr fun x hx => Function.update_of_ne (fun h : x = v => hs (h ▸ hx)) a id).trans
      s.image_id
  have hi (s : Finset V) (hs : v ∈ s) :
      s.image (Function.update id v a) = insert a (s.erase v) := by
    conv_lhs => rw [← Finset.insert_erase hs]
    rw [Finset.image_insert, Function.update_self, hm _ (Finset.notMem_erase v s)]
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro (⟨ht, hvt⟩ | ⟨hat, hvt, ht⟩)
    · exact ⟨t, ht, hm t (by simpa using hvt)⟩
    · have hvt : v ∉ t.erase a := by simpa using hvt
      refine ⟨_, ht, (hi _ (by simp)).trans ?_⟩
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.erase_insert hvt, Finset.insert_erase hat]
  · rintro ⟨s, hs, rfl⟩
    change s.image (Function.update id v a) ∈ (K.stellarSubdivisionB {v} a).faces
    by_cases hvs : v ∈ s
    · have has : a ∉ s := fun h => ha (mem_vertices_iff.2 ⟨s, hs, h⟩)
      have h : (insert a (s.erase v)).erase a = s.erase v :=
        Finset.erase_insert fun h => has (Finset.mem_of_mem_erase h)
      rw [hi s hvs]
      exact Or.inr ⟨Finset.mem_insert_self _ _, by simp [h],
        by rwa [h, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvs]⟩
    · rw [hm s hvs]
      exact Or.inl ⟨hs, by simpa using hvs⟩

/-- Subdivisions at vertices rename the vertices in a finite set to new ones. -/
theorem eqvGen_map_piecewise (f : V → V) (s : Finset V) (hs : ↑s ⊆ K.vertices)
    (hf : Set.InjOn f s) (hd : ∀ v ∈ s, f v ∉ K.vertices) :
    EqvGen IsStellarStep K (K.map fun v => if v ∈ s then f v else v) := by
  induction s using Finset.induction_on with
  | empty => simpa using (map_refl (K := K)).symm ▸ EqvGen.refl K
  | @insert v s hv ih =>
    have hsub : (s : Set V) ⊆ (insert v s : Finset V) :=
      Finset.coe_subset.2 (Finset.subset_insert v s)
    have hv' : v ∈ K.vertices := hs (Finset.mem_insert_self v s)
    have h1 : v ∈ (K.map fun v => if v ∈ s then f v else v).vertices := by
      rw [vertices_map]
      exact ⟨v, hv', if_neg hv⟩
    have h2 : f v ∉ (K.map fun v => if v ∈ s then f v else v).vertices := by
      rw [vertices_map]
      rintro ⟨w, hw, h⟩
      have hvs := Finset.mem_insert_self v s
      by_cases hws : w ∈ s
      · refine hv (hf (hsub hws) hvs ?_ ▸ hws)
        simpa [hws] using h
      · refine hd v hvs (?_ : f v ∈ K.vertices)
        simpa [hws, ← h] using hw
    refine (ih (hsub.trans hs) (hf.mono hsub) fun w hw => hd w (hsub hw)).trans _ _ _
      (.rel _ _ ⟨{v}, h1, f v, h2, ?_⟩)
    rw [stellarSubdivisionB_singleton v h2, map_map]
    refine map_congr fun w hw => ?_
    by_cases hwv : w = v
    · subst hwv
      simp [hv]
    · by_cases hws : w ∈ s
      · have : f w ≠ v := fun h => hd w (hsub hws) (h ▸ hv')
        simp [hws, this]
      · simp [hwv, hws]

/-- Subdivisions at vertices rename the vertices of a finite complex by a permutation. -/
theorem eqvGen_map [Infinite V] (hK : K.faces.Finite) (π : Equiv.Perm V) :
    EqvGen IsStellarStep K (K.map π) := by
  classical
  have hv := finite_vertices hK
  have hi := (hv.union (hv.image π)).infinite_compl
  have := hv.to_subtype
  let e : K.vertices ↪ ↥(K.vertices ∪ π '' K.vertices)ᶜ :=
    (Finite.equivFin K.vertices).toEmbedding.trans (Fin.valEmbedding.trans (hi.natEmbedding _))
  let f (v : V) : V := if h : v ∈ K.vertices then e ⟨v, h⟩ else v
  have hf (v : V) (h : v ∈ K.vertices) : f v = e ⟨v, h⟩ := dif_pos h
  have hinj : Set.InjOn f K.vertices := fun v h w h' hvw => by
    rw [hf v h, hf w h'] at hvw
    exact congrArg Subtype.val (e.injective (Subtype.ext hvw))
  have hd (v : V) (h : v ∈ K.vertices) : f v ∉ K.vertices ∧ f v ∉ π '' K.vertices := by
    rw [hf v h]
    exact ⟨fun h' => (e ⟨v, h⟩).2 (Or.inl h'), fun h' => (e ⟨v, h⟩).2 (Or.inr h')⟩
  have h1 := eqvGen_map_piecewise f hv.toFinset (by simp) (by simpa using hinj)
    fun v h => (hd v (by simpa using h)).1
  have h2 := eqvGen_map_piecewise (K := K.map π) (f ∘ π.symm) (hv.toFinset.image π)
    (by simp [vertices_map]) (by
      rintro _ h _ h' hvw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h'
      exact congrArg π (hinj (by simpa using hv) (by simpa using hw) (by simpa using hvw))) (by
      rintro _ h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      rw [vertices_map]
      simpa using (hd v (by simpa using hv)).2)
  rw [map_congr (g := f) fun v hv => by simp [hv]] at h1
  rw [map_map, map_congr (f := _ ∘ π) (g := f) fun v hv => by simp [hv]] at h2
  exact h1.trans _ _ _ h2.symm

/-! ### Stellar equivalence -/

/-- A stellar subdivision is an exchange, and an exchange is a subdivision followed by the inverse
of one. So two finite complexes are stellar equivalent when stellar exchanges and permutations of
the vertices lead from one to the other. -/
theorem stellarEquivalent_iff_exchanges [Infinite V] (hK : K.faces.Finite) :
    StellarEquivalent K L ↔ ReflTransGen (fun X Y => X.faces.Finite ∧
      ((∃ A B, IsExchangePair X A B ∧ Y = exchange X A B) ∨ ∃ π : Equiv.Perm V, Y = X.map π))
        K L := by
  refine (and_iff_right hK).trans ⟨fun h => ?_, fun h => ?_⟩
  · set r : PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex V → Prop :=
      fun X Y => X.faces.Finite ∧ ((∃ A B, IsExchangePair X A B ∧ Y = exchange X A B) ∨
        ∃ π : Equiv.Perm V, Y = X.map π) with hr
    have hsymm : Std.Symm r := ⟨fun X Y h => by
      obtain ⟨hX, ⟨A, B, h, rfl⟩ | ⟨π, rfl⟩⟩ := h
      · exact ⟨finite_exchange hX, Or.inl ⟨B, A, h.symm, h.exchange_exchange.symm⟩⟩
      · refine ⟨hX.image _, Or.inr ⟨π.symm, ?_⟩⟩
        rw [map_map, Equiv.symm_comp_self]
        exact map_refl.symm⟩
    suffices (K.faces.Finite ↔ L.faces.Finite) ∧ (K.faces.Finite → ReflTransGen r K L) from
      this.2 hK
    clear hK
    induction h with
    | rel X Y h =>
      obtain ⟨A, hA, a, ha, rfl⟩ := h
      have h := isExchangePair_singleton hA ha
      rw [← exchange_singleton hA ha]
      refine ⟨⟨finite_exchange, fun hY => ?_⟩, fun hX => .single ⟨hX, Or.inl ⟨A, {a}, h, rfl⟩⟩⟩
      rw [← h.exchange_exchange]
      exact finite_exchange hY
    | refl X => exact ⟨Iff.rfl, fun _ => .refl⟩
    | symm X Y _ ih =>
      exact ⟨ih.1.symm, fun hY => Std.Symm.symm (r := ReflTransGen r) _ _ (ih.2 (ih.1.2 hY))⟩
    | trans X Y Z _ _ h h' => exact ⟨h.1.trans h'.1, fun hX => (h.2 hX).trans (h'.2 (h.1.1 hX))⟩
  · induction h with
    | refl => exact .refl _
    | @tail X Y _ h ih =>
      refine ih.trans _ _ _ ?_
      obtain ⟨hX, ⟨A, B, h, rfl⟩ | ⟨π, rfl⟩⟩ := h
      · obtain ⟨a, ha⟩ :=
          ((finite_vertices hX).union (finite_vertices (finite_exchange hX))).exists_notMem
        exact .trans _ (X.stellarSubdivisionB A a) _
          (.rel _ _ ⟨A, h.mem, a, fun h' => ha (Or.inl h'), rfl⟩)
          (.symm _ _ (.rel _ _ ⟨B, h.symm.mem, a, fun h' => ha (Or.inr h'),
            h.stellarSubdivisionB_eq a⟩))
      · exact eqvGen_map hX π

/-! ### Bistellar equivalence -/

/-- A finite complex and an isomorphic one differ by a permutation of the vertices. -/
theorem exists_perm_of_isIsomorphic {L : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (h : IsIsomorphic K L) : ∃ π : Equiv.Perm V, L = K.map π := by
  classical
  obtain ⟨e, he⟩ := h
  have := (finite_vertices hK).to_subtype
  let i := (Finite.equivFin K.vertices).symm
  obtain ⟨π, hπ⟩ := MulAction.isMultiplyPretransitive_iff.1
    (Equiv.Perm.isMultiplyPretransitive V (Nat.card K.vertices))
    (i.toEmbedding.trans (Function.Embedding.subtype _))
    ((i.trans e).toEmbedding.trans (Function.Embedding.subtype _))
  have hπ' (v : K.vertices) : π v = e v := by
    have : π ((i (i.symm v) : K.vertices) : V) = e (i (i.symm v)) :=
      DFunLike.congr_fun hπ (i.symm v)
    rwa [Equiv.apply_symm_apply] at this
  have hs (s : Finset K.vertices) :
      (s.map (Function.Embedding.subtype _)).image π =
        s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) := by
    simp only [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => hπ' v
  refine ⟨π, PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, ?_⟩)⟩
  · have h1 : ∀ x ∈ t, x ∈ L.vertices := fun x hx => mem_vertices_iff.2 ⟨t, ht, hx⟩
    have h2 : ((t.subtype (· ∈ L.vertices)).map e.symm.toEmbedding).map
        (e.toEmbedding.trans (Function.Embedding.subtype _)) = t := by
      have h3 : e.symm.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _)) =
          Function.Embedding.subtype (· ∈ L.vertices) := by
        ext x
        simp
      rw [Finset.map_map, h3]
      exact Finset.subtype_map_of_mem h1
    refine ⟨_, (he _).2 (h2.symm ▸ ht), (hs _).trans h2⟩
  · rintro ⟨s, hs', rfl⟩
    have h1 : ∀ x ∈ s, x ∈ K.vertices := fun x hx => mem_vertices_iff.2 ⟨s, hs', hx⟩
    have h2 := hs (s.subtype (· ∈ K.vertices))
    have h3 := he (s.subtype (· ∈ K.vertices))
    rw [← h2, Finset.subtype_map_of_mem h1] at h3
    exact h3.1 hs'

/-- Renaming the vertices gives an isomorphic complex. -/
theorem isIsomorphic_map (π : Equiv.Perm V) : IsIsomorphic K (K.map π) := by
  have hm (s : Finset V) : s.image π ∈ (K.map π).faces ↔ s ∈ K.faces :=
    ⟨fun ⟨u, hu, h⟩ => Finset.image_injective π.injective h ▸ hu, fun h => ⟨s, h, rfl⟩⟩
  refine ⟨π.subtypeEquiv fun v => ?_, fun s => ?_⟩
  · have := hm {v}
    rw [Finset.image_singleton] at this
    exact this.symm
  · rw [← hm]
    simp only [Finset.map_eq_image, Finset.image_image]
    rfl

/-- Renaming the vertices turns bistellar moves into bistellar moves. -/
theorem isBistellarMoveOfDim_map {n : ℕ} {L : PreAbstractSimplicialComplex V} (π : Equiv.Perm V)
    (h : K.IsBistellarMoveOfDim n L) : (K.map π).IsBistellarMoveOfDim n (L.map π) := by
  have hi := π.injective
  have hm (X : PreAbstractSimplicialComplex V) (s : Finset V) :
      s.image π ∈ (X.map π).faces ↔ s ∈ X.faces :=
    ⟨fun ⟨u, hu, h⟩ => Finset.image_injective hi h ▸ hu, fun h => ⟨s, h, rfl⟩⟩
  have hsurj (t : Finset V) : ∃ u : Finset V, t = u.image π :=
    ⟨t.image π.symm, by simp [Finset.image_image]⟩
  have hsub (s t : Finset V) : s.image π ⊆ t.image π ↔ s ⊆ t := Finset.image_subset_image_iff hi
  obtain ⟨A, B, hA, hB, hd, hB', hl, hc, rfl⟩ := h
  refine ⟨A.image π, B.image π, (hm K A).2 hA, hB.image π, (Finset.disjoint_image hi).2 hd,
    fun h => hB' ((hm K B).1 h), Set.ext fun t => ?_, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj t
    have := Set.ext_iff.1 hl u
    simp only [link, Set.mem_ofPred_eq, ssubset_iff_subset_not_subset] at this ⊢
    rwa [Finset.image_nonempty, Finset.disjoint_image hi, ← Finset.image_union, hm, hsub, hsub]
  · rwa [Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi]
  · refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
    obtain ⟨u, rfl⟩ := hsurj t
    rw [hm]
    simp only [bistellarFlip, Set.mem_union, Set.mem_ofPred_eq]
    rw [Finset.image_nonempty, ← Finset.image_union, hm, hsub, hsub]

/-- A finite series of bistellar moves and permutations of the vertices can be made with the
permutations at the end. -/
theorem bistellarEquivalent_iff_steps [Infinite V] {n : ℕ} (hK : K.faces.Finite) :
    BistellarEquivalent n K L ↔ ReflTransGen (fun X Y => X.faces.Finite ∧
      (X.IsBistellarMoveOfDim n Y ∨ ∃ π : Equiv.Perm V, Y = X.map π)) K L := by
  refine (and_iff_right hK).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨K', h, h'⟩
    have h1 : K'.faces.Finite ∧ ReflTransGen (fun X Y => X.faces.Finite ∧
        (X.IsBistellarMoveOfDim n Y ∨ ∃ π : Equiv.Perm V, Y = X.map π)) K K' := by
      clear h'
      induction h with
      | refl => exact ⟨hK, .refl⟩
      | tail _ h ih =>
        refine ⟨?_, ih.2.tail ⟨ih.1, Or.inl h⟩⟩
        obtain ⟨A, B, -, rfl⟩ := isBistellarMoveOfDim_iff.1 h
        exact finite_exchange ih.1
    obtain ⟨π, rfl⟩ := exists_perm_of_isIsomorphic h1.1 h'
    exact h1.2.tail ⟨h1.1, Or.inr ⟨π, rfl⟩⟩
  · suffices ∃ K' π, ReflTransGen (IsBistellarMoveOfDim n) K K' ∧
        L = K'.map (π : Equiv.Perm V) by
      obtain ⟨K', π, h', rfl⟩ := this
      exact ⟨K', h', isIsomorphic_map π⟩
    induction h with
    | refl => exact ⟨K, Equiv.refl V, .refl, map_refl.symm⟩
    | @tail X Y _ h ih =>
      obtain ⟨K', π, h', rfl⟩ := ih
      obtain ⟨-, h | ⟨ρ, rfl⟩⟩ := h
      · refine ⟨Y.map π.symm, π, h'.tail ?_, ?_⟩
        · have := isBistellarMoveOfDim_map π.symm h
          rw [map_map, Equiv.symm_comp_self] at this
          exact map_refl (K := K') ▸ this
        · rw [map_map, Equiv.self_comp_symm]
          exact map_refl.symm
      · exact ⟨K', π.trans ρ, h', map_map _ _⟩

/-! ### Pure complexes -/

/-- In a pure complex of dimension `n` a bistellar move is made on `n + 2` vertices. -/
theorem card_add_card_of_pure {n : ℕ} (hK : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1)
    {A B : Finset V} (h : K.IsBistellarPair A B) : A.card + B.card = n + 2 := by
  obtain ⟨hA, ⟨b, hb⟩, hd, -, h⟩ := h
  have hb' : A ∪ B.erase b ∈ K.faces := by
    rcases (B.erase b).eq_empty_or_nonempty with h0 | h0
    · rwa [h0, Finset.union_empty]
    · exact (h _ h0 (hd.mono_right (Finset.erase_subset b B))).2 (Finset.erase_ssubset hb)
  obtain ⟨t, ht, hs, hc⟩ := hK _ hb'
  have hAt : A ∪ t \ A = t :=
    Finset.union_sdiff_of_subset (Finset.subset_union_left.trans hs)
  have h1 : B.erase b ⊆ t \ A := Finset.subset_sdiff.2
    ⟨Finset.subset_union_right.trans hs, (hd.mono_right (Finset.erase_subset b B)).symm⟩
  have h2 : t \ A ⊂ B := by
    rcases (t \ A).eq_empty_or_nonempty with h0 | h0
    · exact h0 ▸ Finset.empty_ssubset.2 ⟨b, hb⟩
    · exact (h _ h0 Finset.disjoint_sdiff).1 (hAt.symm ▸ ht)
  have h3 := Finset.card_le_card h1
  have h4 := Finset.card_lt_card h2
  rw [Finset.card_erase_of_mem hb] at h3
  rw [← hAt, Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hc
  omega

/-- A bistellar move keeps a complex pure. -/
theorem pure_bistellarFlip {n : ℕ}
    (hK : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n + 1)
    {A B : Finset V} (h : K.IsBistellarPair A B) :
    ∀ s ∈ (K.bistellarFlip A B).faces, ∃ t ∈ (K.bistellarFlip A B).faces,
      s ⊆ t ∧ t.card = n + 1 := by
  have hc := card_add_card_of_pure hK h
  obtain ⟨hA, ⟨b, hb⟩, hd, -, h⟩ := h
  have key (s : Finset V) (hs : s ⊆ A ∪ B) (hAs : ¬ A ⊆ s) :
      ∃ t ∈ (K.bistellarFlip A B).faces, s ⊆ t ∧ t.card = n + 1 := by
    obtain ⟨a, ha, has⟩ := Finset.not_subset.1 hAs
    have haB := Finset.disjoint_left.1 hd ha
    have hcard : ((A ∪ B).erase a).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ ha), Finset.card_union_of_disjoint hd]
      omega
    exact ⟨(A ∪ B).erase a, Or.inr ⟨Finset.card_pos.1 (by omega), Finset.erase_subset _ _,
      fun h => Finset.notMem_erase a _ (h ha)⟩, Finset.subset_erase.2 ⟨hs, has⟩, hcard⟩
  rintro s (⟨hs, hAs⟩ | ⟨-, hs, hAs⟩)
  · obtain ⟨t, ht, hst, htc⟩ := hK s hs
    by_cases hAt : A ⊆ t
    · refine key s (hst.trans ?_) hAs
      rw [← Finset.union_sdiff_of_subset hAt]
      refine Finset.union_subset_union_right ?_
      rcases (t \ A).eq_empty_or_nonempty with h0 | h0
      · simp [h0]
      · exact ((h _ h0 Finset.disjoint_sdiff).1
          ((Finset.union_sdiff_of_subset hAt).symm ▸ ht)).subset
    · exact ⟨t, Or.inl ⟨ht, hAt⟩, hst, htc⟩
  · exact key s hs hAs

end Published3
