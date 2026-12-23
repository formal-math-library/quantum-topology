import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Signs
import Canon.SimplicialComplex.SingularManifold

/-!
# Signed lists of tetrahedra

A list of tetrahedra in which every triangle lies in at most two of them is a simplicial complex.
Signs of the tetrahedra cancel on the triangles of two tetrahedra iff they are an orientation of
this complex.

## Main definitions and results

* `Published3.Links.SignedList.complex`, `Published3.Links.SignedList.positive`: the complex of a
  list and the tetrahedra that are positive for given signs.
* `Published3.Links.SignedList.isSigned_iff`.
-/

namespace Published3.Links.SignedList

open Equiv Finset LowDimensionalTopology LowDimensionalTopology.ListedGroup NormalSurfaces

/-- The sign of an order of four places, from the first place and the order of the others. -/
theorem sign_eq : ∀ π : Perm (Fin 4), (Perm.sign π : ℤ) = (-1) ^ (π 0 : ℕ) *
    ((if π 2 < π 1 then -1 else 1) * ((if π 3 < π 1 then -1 else 1) *
      if π 3 < π 2 then -1 else 1)) := by
  decide

/-- The sign of the order that puts the place `a` first. -/
theorem sign_cycle (a : Fin 4) : (Perm.sign (Fin.cycleRange a).symm : ℤ) = (-1) ^ (a : ℕ) := by
  rw [Perm.sign_symm, Fin.sign_cycleRange]
  simp

/-- Two signed orders are not both positive or both negative iff their signs cancel. -/
theorem opposite_iff : ∀ (x y : ℤˣ) (p q : Bool),
    ((x = 1 ↔ p = true) ↔ ¬ (y = 1 ↔ q = true)) ↔ (x : ℤ) * signOf p + y * signOf q = 0 := by
  decide

variable {ι : Type*} {T : ι → Fin 4 → ℕ} {K : PreAbstractSimplicialComplex ℕ}

/-- Signs of increasing tetrahedra are an orientation of their complex iff they cancel on every
common triangle. -/
theorem isOrientation_iff [Finite ι] (hT : ∀ i, StrictMono (T i))
    (hinj : ∀ i j, univ.image (T i) = univ.image (T j) → i = j)
    (hK : K.faces = {t | t.Nonempty ∧ ∃ i, t ⊆ univ.image (T i)}) (σ : ι → Bool) :
    K.IsOrientation {v | ∃ i, ∃ π : Perm (Fin 4), v = T i ∘ π ∧
        (Perm.sign π = 1 ↔ σ i = true)} ↔
      ∀ i j, ∀ a b : Fin 4, i ≠ j → T i ∘ a.succAbove = T j ∘ b.succAbove →
        (-1) ^ (a : ℕ) * signOf (σ i) + (-1) ^ (b : ℕ) * signOf (σ j) = 0 := by
  have himage (i : ι) (π : Perm (Fin 4)) : univ.image (T i ∘ π) = univ.image (T i) := by
    rw [← image_image, image_univ_equiv]
  have hcard (i : ι) : (univ.image (T i)).card = 4 := by
    rw [card_image_of_injective _ (hT i).injective, card_univ, Fintype.card_fin]
  have hex {v : Fin 4 → ℕ} (hv : Function.Injective v) (hf : univ.image v ∈ K.faces) :
      ∃ i, ∃ π : Perm (Fin 4), v = T i ∘ π := by
    rw [hK] at hf
    obtain ⟨-, i, hi⟩ := hf
    have he : univ.image v = univ.image (T i) := eq_of_subset_of_card_le hi (by
      rw [hcard, card_image_of_injective _ hv, card_univ, Fintype.card_fin])
    have h (k : Fin 4) : ∃ m, T i m = v k := by
      have := he.subset (mem_image_of_mem v (mem_univ k))
      simpa using this
    choose f hf using h
    have hfi : Function.Injective f := fun k m e => hv (by rw [← hf, ← hf, e])
    exact ⟨i, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi),
      funext fun k => (hf k).symm⟩
  have hface (i : ι) (π : Perm (Fin 4)) :
      Function.Injective (T i ∘ π) ∧ univ.image (T i ∘ π) ∈ K.faces := by
    refine ⟨(hT i).injective.comp π.injective, ?_⟩
    rw [hK, himage]
    exact ⟨univ_nonempty.image _, i, subset_rfl⟩
  have hmem (i : ι) (π : Perm (Fin 4)) : T i ∘ π ∈ {v | ∃ i, ∃ π : Perm (Fin 4), v = T i ∘ π ∧
        (Perm.sign π = 1 ↔ σ i = true)} ↔ (Perm.sign π = 1 ↔ σ i = true) := by
    refine ⟨fun ⟨j, ρ, e, h⟩ => ?_, fun h => ⟨i, π, rfl, h⟩⟩
    obtain rfl : i = j := hinj i j (by rw [← himage i π, e, himage])
    obtain rfl : π = ρ := Equiv.ext fun k => (hT i).injective (congrFun e k)
    exact h
  constructor
  · intro h i j a b hij hab
    have h1 := h.2.2.1 (T i ∘ (Fin.cycleRange a).symm) (T j ∘ (Fin.cycleRange b).symm)
      (hface _ _).1 (hface _ _).2 (hface _ _).1 (hface _ _).2
    have hsucc (k : Fin 3) : (T i ∘ (Fin.cycleRange a).symm) k.succ =
        (T j ∘ (Fin.cycleRange b).symm) k.succ := by
      rw [Function.comp_apply, Function.comp_apply, Fin.cycleRange_symm_succ,
        Fin.cycleRange_symm_succ]
      exact congrFun hab k
    have h2 := h1 (fun h0 => hij (hinj i j ?_)) fun k hk => ?_
    · rw [hmem, hmem, opposite_iff, sign_cycle, sign_cycle] at h2
      exact h2
    · rw [← himage i (Fin.cycleRange a).symm, ← himage j (Fin.cycleRange b).symm]
      exact congrArg (univ.image ·) (funext fun k => Fin.cases h0 hsucc k)
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
      exact hsucc k
  · intro h
    refine ⟨?_, fun v hv hf π => ?_, fun v w hv hf hw hg h0 hvw => ?_, ?_, ?_⟩
    · rintro _ ⟨i, π, rfl, -⟩
      exact hface i π
    · obtain ⟨i, ρ, rfl⟩ := hex hv hf
      rw [hmem, show (T i ∘ ρ) ∘ π = T i ∘ (ρ * π) from rfl, hmem, Perm.sign_mul]
      rcases Int.units_eq_one_or (Perm.sign ρ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Perm.sign π) with h2 | h2 <;> simp [h1, h2]
    · obtain ⟨i, π, rfl⟩ := hex hv hf
      obtain ⟨j, ρ, rfl⟩ := hex hw hg
      rw [hmem, hmem, opposite_iff]
      have hij : i ≠ j := by
        rintro rfl
        have hne : π 0 ≠ ρ 0 := fun e => h0 (congrArg (T i) e)
        obtain ⟨k, hk⟩ := ρ.surjective (π 0)
        by_cases h : k = 0
        · exact hne (by rw [← hk, h])
        · exact h (π.injective (((hT i).injective (hvw k h)).trans hk))
      have hrange (i : ι) (π : Perm (Fin 4)) :
          Set.range (T i ∘ (π 0).succAbove) = (T i ∘ π) '' {0}ᶜ := by
        rw [Set.range_comp, Fin.range_succAbove, Set.image_comp, Set.image_compl_eq π.bijective,
          Set.image_singleton]
      have heq : T i ∘ (π 0).succAbove = T j ∘ (ρ 0).succAbove :=
        ((hT i).comp (Fin.strictMono_succAbove _)).range_inj
          ((hT j).comp (Fin.strictMono_succAbove _)) |>.1 (by
            rw [hrange, hrange]
            exact Set.image_congr fun k hk => hvw k hk)
      have hlt {k m : Fin 4} (hk : k ≠ 0) (hm : m ≠ 0) : π k < π m ↔ ρ k < ρ m := by
        rw [← (hT i).lt_iff_lt, ← (hT j).lt_iff_lt]
        exact iff_of_eq (congrArg₂ _ (hvw k hk) (hvw m hm))
      have key := h i j _ _ hij heq
      rw [sign_eq π, sign_eq ρ]
      simp only [hlt (k := 2) (m := 1) (by decide) (by decide),
        hlt (k := 3) (m := 1) (by decide) (by decide),
        hlt (k := 3) (m := 2) (by decide) (by decide)]
      linear_combination ((if ρ 2 < ρ 1 then -1 else 1) * ((if ρ 3 < ρ 1 then -1 else 1) *
        if ρ 3 < ρ 2 then -1 else 1)) * key
    · rw [hK]
      exact (Set.finite_iUnion fun i => (univ.image (T i)).powerset.finite_toSet).subset
        fun t ⟨_, i, hi⟩ => Set.mem_iUnion.2 ⟨i, mem_coe.2 (mem_powerset.2 hi)⟩
    · rw [hK]
      rintro t ⟨-, i, hi⟩
      exact (card_le_card hi).trans (hcard i).le

variable (c : ℕ × List (List ℕ)) (s : List Bool)

/-- The complex of a list of tetrahedra. Its simplices are the nonempty sets of labels of one
tetrahedron. -/
def complex : PreAbstractSimplicialComplex ℕ where
  faces := {t | t.Nonempty ∧ ∃ l ∈ c.2, t ⊆ l.toFinset}
  isRelLowerSet_faces := fun _ ⟨ht, l, hl, h⟩ =>
    ⟨ht, fun _ hu hne => ⟨hne, l, hl, hu.trans h⟩⟩

/-- The vertex number `k` of the tetrahedron number `i`, in increasing order. -/
def vertex (i : Fin (tetraList c).length) (k : Fin 4) : ℕ :=
  ((tetraList c).getD i []).getD k 0

/-- The positive orders of the tetrahedra: the even orders of those with sign `true` and the odd
orders of the others. -/
def positive : Set (Fin 4 → ℕ) :=
  {v | ∃ i, ∃ π : Perm (Fin 4), v = vertex c i ∘ π ∧ (Perm.sign π = 1 ↔ s.getD i false = true)}

variable {c s}

theorem getD_mem {T : List (List ℕ)} {i : ℕ} (hi : i < T.length) : T.getD i [] ∈ T := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The coefficient of a triangle, as a sum over its tetrahedra. -/
theorem exists_faceCoeff_eq {T : List (List ℕ)} (hT : ∀ l ∈ T, l.Pairwise (· < ·) ∧ l.length = 4)
    {u : List ℕ} (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) :
    ∃ x : ℕ → ℤ, (∀ i < T.length, ∀ a, faceWithout (T.getD i []) a = u →
        x i = (-1) ^ (a : ℕ) * signOf (s.getD i false)) ∧
      faceCoeff (signedFaces T s) u = ∑ i ∈ facePlaces T u, x i := by
  have h (i : ℕ) : ∃ d : ZMod 2, i < T.length → ∀ a, faceWithout (T.getD i []) a = u →
      ((a : ℕ) : ZMod 2) = d := by
    by_cases h : ∃ a, faceWithout (T.getD i []) a = u
    · obtain ⟨a, ha⟩ := h
      refine ⟨(a : ℕ), fun hi b hb => ?_⟩
      obtain ⟨h1, h4⟩ := hT _ (getD_mem hi)
      rw [faceWithout_injective h1 h4 (hb.trans ha.symm)]
    · exact ⟨0, fun _ a ha => (h ⟨a, ha⟩).elim⟩
  choose δ hδ using h
  refine ⟨_, fun i hi a ha => ?_, faceCoeff_signedFaces hT hu h3
    (fun i => if s.getD i false then 0 else 1) δ (fun _ _ => rfl) hδ⟩
  rw [← hδ i hi a ha]
  generalize s.getD i false = σ
  clear ha
  revert a σ
  decide

/-- Three increasing labels are a side iff they lie in one tetrahedron only. -/
theorem isSide_iff (hc : Manifold3.IsTetrahedronList c) {a b e : ℕ} (hab : a < b) (hbe : b < e) :
    Haken.isSide c a b e = true ↔ (facePlaces (tetraList c) [a, b, e]).card = 1 := by
  simp only [Haken.isSide, hab, hbe, decide_true, Bool.true_and, beq_iff_eq,
    NormalSurface.sumBelow_eq]
  rw [facePlaces, card_filter]
  refine Eq.congr (sum_congr rfl fun i hi => ?_) rfl
  obtain ⟨-, -, -, -, h4⟩ := exists_member_of_mem_tetraList hc (getD_mem (mem_range.1 hi))
  have hidx (v : ℕ) : ((tetraList c).getD i []).idxOf v < 4 ↔ v ∈ (tetraList c).getD i [] := by
    rw [← h4, List.idxOf_lt_length_iff]
  have hq : Haken.isQuadOver (tetraList c) i a b e = true ↔
      [a, b, e] ⊆ (tetraList c).getD i [] := by
    simp [Haken.isQuadOver, h4, hidx, List.subset_def, -List.getD_eq_getElem?_getD]
  by_cases h : [a, b, e] ⊆ (tetraList c).getD i []
  · rw [if_pos h, hq.2 h, cond_true]
  · rw [if_neg h, Bool.eq_false_iff.2 fun e' => h (hq.1 e'), cond_false]

/-- The tetrahedra of a list are increasing lists of four labels. -/
theorem pairwise_and_length (hc : Manifold3.IsTetrahedronList c) :
    ∀ l ∈ tetraList c, l.Pairwise (· < ·) ∧ l.length = 4 := fun _ hl =>
  (exists_member_of_mem_tetraList hc hl).choose_spec.2.2

theorem pairwise_faceWithout {l : List ℕ} (hl : l.Pairwise (· < ·)) (h4 : l.length = 4)
    (a : Fin 4) : (faceWithout l a).Pairwise (· < ·) := by
  match l, h4 with
  | [_, _, _, _], _ =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hl
    fin_cases a <;> simp [faceWithout] <;> omega

theorem length_faceWithout (l : List ℕ) (a : Fin 4) : (faceWithout l a).length = 3 := by
  fin_cases a <;> rfl

/-- Three increasing labels are a side iff they lie in one tetrahedron only. -/
theorem mem_sideList_iff (hc : Manifold3.IsTetrahedronList c) {u : List ℕ}
    (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) :
    u ∈ sideList c ↔ (facePlaces (tetraList c) u).card = 1 := by
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 h3
  have hxy : x < y := by simp at hu; omega
  have hyz : y < z := by simp at hu; omega
  rw [← isSide_iff hc hxy hyz, mem_sideList]
  constructor
  · rintro ⟨a, b, e, -, h, he⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.1 ((isSide_iff hc hxy hyz).1 h)
    obtain ⟨hi, hsub⟩ := mem_filter.1 (hi.ge (mem_singleton_self i))
    obtain ⟨k, hk, hmem, -⟩ := exists_member_of_mem_tetraList hc (getD_mem (mem_range.1 hi))
    have hle {v : ℕ} (hv : v ∈ [x, y, z]) : v ≤ c.1 := ((hc k hk).2.2 v ((hmem v).1 (hsub hv))).2
    exact ⟨x, y, z, ⟨hle (by simp), hle (by simp), hle (by simp)⟩, h, rfl⟩

theorem strictMono_vertex (hc : Manifold3.IsTetrahedronList c) (i) : StrictMono (vertex c i) := by
  obtain ⟨hl, h4⟩ := pairwise_and_length hc _ (getD_mem i.2)
  have h (k : Fin 4) : vertex c i k = ((tetraList c).getD i [])[(k : ℕ)]'(by omega) :=
    List.getD_eq_getElem _ _ _
  intro k m hkm
  rw [h, h]
  exact List.pairwise_iff_getElem.1 hl _ _ _ _ hkm

theorem image_vertex (hc : Manifold3.IsTetrahedronList c) (i) :
    univ.image (vertex c i) = ((tetraList c).getD i []).toFinset := by
  have h4 := (pairwise_and_length hc _ (getD_mem i.2)).2
  ext v
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem, vertex]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega, (List.getD_eq_getElem _ _ _).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, by omega⟩, List.getD_eq_getElem _ _ _⟩

theorem faceWithout_eq (i : Fin (tetraList c).length) (a : Fin 4) :
    faceWithout ((tetraList c).getD i []) a = List.ofFn (vertex c i ∘ a.succAbove) := by
  fin_cases a <;> rfl

theorem faces_complex (hc : Manifold3.IsTetrahedronList c) :
    (complex c).faces = {t | t.Nonempty ∧ ∃ i, t ⊆ univ.image (vertex c i)} := by
  ext t
  refine and_congr_right fun _ => ⟨fun ⟨l, hl, h⟩ => ?_, fun ⟨i, h⟩ => ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (mem_tetraList.2 ⟨l, hl, rfl⟩)
    refine ⟨⟨i, hi⟩, fun v hv => ?_⟩
    have hv := List.mem_toFinset.1 (h hv)
    rw [image_vertex hc, List.mem_toFinset, List.getD_eq_getElem _ _ hi, he, mem_sortLabels]
    exact ⟨((hc l hl).2.2 v hv).2, hv⟩
  · obtain ⟨k, hk, hmem, -⟩ := exists_member_of_mem_tetraList hc (getD_mem i.2)
    refine ⟨k, hk, fun v hv => ?_⟩
    have hv := h hv
    rw [image_vertex hc, List.mem_toFinset] at hv
    exact List.mem_toFinset.2 ((hmem v).1 hv)

/-- In a list of tetrahedra in which every triangle lies in at most two of them, the signs pass the
test iff the orders that they make positive are an orientation of the complex of the list. -/
theorem isSigned_iff (hc : Manifold3.IsTetrahedronList c)
    (h2 : ∀ u : List ℕ, u.Pairwise (· < ·) → u.length = 3 →
      (facePlaces (tetraList c) u).card ≤ 2) :
    DiscDatum.isSigned c s = true ↔ (complex c).IsOrientation (positive c s) := by
  have hT := pairwise_and_length hc
  have hinj (i j : Fin (tetraList c).length)
      (h : univ.image (vertex c i) = univ.image (vertex c j)) : i = j := by
    rw [image_vertex hc, image_vertex hc] at h
    have h := Haken.eq_of_toFinset_eq_of_mem_tetraList (getD_mem i.2) (getD_mem j.2) h
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h
    exact Fin.ext ((nodup_tetraList c).getElem_inj_iff.1 h)
  have hsub {i : ℕ} (hi : i < (tetraList c).length) {u : List ℕ} (hu : u.Pairwise (· < ·))
      (h3 : u.length = 3) :
      i ∈ facePlaces (tetraList c) u ↔ ∃ a, faceWithout ((tetraList c).getD i []) a = u := by
    rw [exists_faceWithout_iff (hT _ (getD_mem hi)).1 (hT _ (getD_mem hi)).2 hu h3, facePlaces,
      mem_filter, mem_range, and_iff_right hi]
  rw [positive, isOrientation_iff (σ := fun i => s.getD i false) (strictMono_vertex hc) hinj
    (faces_complex hc)]
  simp only [DiscDatum.isSigned, boundsTest, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq, exists_eq_right]
  refine ⟨fun h i j a b hij hab => ?_, fun h => ⟨fun q hq => ?_, fun u hu => ?_⟩⟩
  · have hu := pairwise_faceWithout (hT _ (getD_mem i.2)).1 (hT _ (getD_mem i.2)).2 a
    have h3 := length_faceWithout ((tetraList c).getD i []) a
    have hb : faceWithout ((tetraList c).getD j []) b =
        faceWithout ((tetraList c).getD i []) a := by
      rw [faceWithout_eq, faceWithout_eq, hab]
    obtain ⟨x, hx, hcoeff⟩ := exists_faceCoeff_eq (s := s) hT hu h3
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    have he : {(i : ℕ), (j : ℕ)} = facePlaces (tetraList c) _ := eq_of_subset_of_card_le
      (insert_subset ((hsub i.2 hu h3).2 ⟨a, rfl⟩)
        (singleton_subset_iff.2 ((hsub j.2 hu h3).2 ⟨b, hb⟩)))
      ((h2 _ hu h3).trans (card_pair hne).ge)
    rw [← he, sum_pair hne, hx i i.2 a rfl, hx j j.2 b hb] at hcoeff
    rw [← hcoeff]
    refine (h.1 (faceWithout ((tetraList c).getD i []) a, _) (List.mem_flatMap.2 ⟨i,
      List.mem_range.2 i.2, tetraFaces_eq _ _ ▸ List.mem_map.2
        ⟨a, List.mem_finRange a, rfl⟩⟩)).resolve_left fun hs => ?_
    rw [mem_sideList_iff hc hu h3, ← he, card_pair hne] at hs
    omega
  · obtain ⟨i, hi, a, hq⟩ := mem_signedFaces hq
    have hu := pairwise_faceWithout (hT _ (getD_mem hi)).1 (hT _ (getD_mem hi)).2 a
    have h3 := length_faceWithout ((tetraList c).getD i []) a
    rw [← hq] at hu h3
    have hpos := card_pos.2 ⟨i, (hsub hi hu h3).2 ⟨a, hq.symm⟩⟩
    rw [mem_sideList_iff hc hu h3, or_iff_not_imp_left]
    intro hne
    obtain ⟨i, j, hij, he⟩ := card_eq_two.1 (show (facePlaces (tetraList c) q.1).card = 2 by
      have := h2 _ hu h3
      omega)
    have hi : i ∈ facePlaces (tetraList c) q.1 := by simp [he]
    have hj : j ∈ facePlaces (tetraList c) q.1 := by simp [he]
    have hi' := mem_range.1 (mem_filter.1 hi).1
    have hj' := mem_range.1 (mem_filter.1 hj).1
    obtain ⟨a, ha⟩ := (hsub hi' hu h3).1 hi
    obtain ⟨b, hb⟩ := (hsub hj' hu h3).1 hj
    obtain ⟨x, hx, hcoeff⟩ := exists_faceCoeff_eq (s := s) hT hu h3
    rw [hcoeff, he, sum_pair hij, hx i hi' a ha, hx j hj' b hb]
    refine h ⟨i, hi'⟩ ⟨j, hj'⟩ a b (fun e => hij (congrArg Fin.val e)) (List.ofFn_injective ?_)
    rw [← faceWithout_eq, ← faceWithout_eq, ha, hb]
  · obtain ⟨p, q, r, -, hs, rfl⟩ := mem_sideList.1 hu
    have hpqr : p < q ∧ q < r := by
      simp only [Haken.isSide, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨hs.1, hs.2.1⟩
    have hu' : [p, q, r].Pairwise (· < ·) := by simp; omega
    obtain ⟨i, he⟩ := card_eq_one.1 ((mem_sideList_iff hc hu' rfl).1 hu)
    have hi : i ∈ facePlaces (tetraList c) [p, q, r] := by simp [he]
    have hi' := mem_range.1 (mem_filter.1 hi).1
    obtain ⟨a, ha⟩ := (hsub hi' hu' rfl).1 hi
    obtain ⟨x, hx, hcoeff⟩ := exists_faceCoeff_eq (s := s) hT hu' rfl
    rw [hcoeff, he, sum_singleton, hx i hi' a ha]
    generalize s.getD i false = σ
    clear ha
    revert a σ
    decide

end Published3.Links.SignedList
