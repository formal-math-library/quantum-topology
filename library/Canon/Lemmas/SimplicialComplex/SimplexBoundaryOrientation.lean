import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Mathlib.GroupTheory.Perm.Fin

/-!
# The boundary of the standard simplex: its vertex order and its orientation

The boundary `∂Δⁿ⁺¹` of the standard `(n + 1)`-simplex has the `n + 2` basis vectors
`Finsupp.single k 1` of `Fin (n + 2) →₀ ℝ` as vertices, and every set of `n + 1` of them spans an
`n`-simplex. This file gives it the order of the indices and the orientation induced from the
simplex `⟨e₀, …, eₙ₊₁⟩`.

* `Geometry.SimplicialComplex.stdSimplexBoundary.listSign`: the sign of a list of all `n + 2`
  basis vectors, that is, the sign of the permutation that it is; `0` on other lists.
* `Geometry.SimplicialComplex.stdSimplexBoundary.orientation`: the boundary orientation of
  `∂Δⁿ⁺¹` in dimension `n`: a list of `n + 1` distinct basis vectors gets the sign of the list
  of all basis vectors that starts with the missing one and goes on with the given list.
* `Geometry.SimplicialComplex.stdSimplexBoundary.vertexOrder`: the order of the vertices by their
  indices, `vertex` the vertex with a given index and `facet k` the `n`-simplex opposite to the
  vertex `k`.
* `Geometry.SimplicialComplex.stdSimplexBoundary.orientation_toFun_succAbove`: the increasing
  list of the vertices of `facet k` has the sign `(-1) ^ k`.
-/

open Geometry Geometry.SimplicialComplex

namespace Geometry.SimplicialComplex.stdSimplexBoundary

noncomputable section

variable {n : ℕ}

open scoped Classical in
/-- The sign of a list `h` of `n + 2` vectors of `Fin (n + 2) →₀ ℝ`: the sign of the permutation
`π` when `h` lists the basis vectors as `Finsupp.single (π 0) 1, …, Finsupp.single (π (n + 1)) 1`,
and `0` when `h` is no list of all basis vectors. -/
def listSign (h : Fin (n + 2) → (Fin (n + 2) →₀ ℝ)) : ℤ :=
  ∑ π : Equiv.Perm (Fin (n + 2)),
    if h = (fun i => Finsupp.single (π i) (1 : ℝ)) then (Equiv.Perm.sign π : ℤ) else 0

/-- The sign of the list of the basis vectors in the order given by a permutation `π` is the sign
of `π`. -/
theorem listSign_single (π : Equiv.Perm (Fin (n + 2))) :
    listSign (fun i => Finsupp.single (π i) (1 : ℝ)) = (Equiv.Perm.sign π : ℤ) := by
  classical
  unfold listSign
  rw [Finset.sum_eq_single π]
  · exact if_pos rfl
  · intro ρ _ hρ
    refine if_neg fun h => hρ (Equiv.ext fun i => ?_)
    exact (single_one_injective (congrFun h i)).symm
  · intro h
    exact absurd (Finset.mem_univ π) h

/-- A list of basis vectors whose indices repeat has sign `0`. -/
theorem listSign_single_of_not_injective {F : Fin (n + 2) → Fin (n + 2)}
    (hF : ¬ Function.Injective F) : listSign (fun i => Finsupp.single (F i) (1 : ℝ)) = 0 := by
  classical
  unfold listSign
  refine Finset.sum_eq_zero fun π _ => if_neg fun h => hF ?_
  have hFπ : F = π := funext fun i => single_one_injective (congrFun h i)
  rw [hFπ]
  exact π.injective

/-- A list of basis vectors with distinct indices has sign `1` or `-1`. -/
theorem listSign_single_of_injective {F : Fin (n + 2) → Fin (n + 2)} (hF : Function.Injective F) :
    listSign (fun i => Finsupp.single (F i) (1 : ℝ)) = 1 ∨
      listSign (fun i => Finsupp.single (F i) (1 : ℝ)) = -1 := by
  have h := listSign_single (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF))
  simp only [Equiv.ofBijective_apply] at h
  rw [h]
  rcases Int.units_eq_one_or
    (Equiv.Perm.sign (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF))) with h' | h'
  · exact Or.inl (by rw [h']; rfl)
  · exact Or.inr (by rw [h']; rfl)

/-- Permuting a list multiplies its sign by the sign of the permutation. -/
theorem listSign_comp_perm (h : Fin (n + 2) → (Fin (n + 2) →₀ ℝ))
    (σ : Equiv.Perm (Fin (n + 2))) :
    listSign (h ∘ σ) = (Equiv.Perm.sign σ : ℤ) * listSign h := by
  classical
  unfold listSign
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π => ?_
  have hiff : h ∘ σ = (fun i => Finsupp.single (π i) (1 : ℝ)) ↔
      h = fun i => Finsupp.single ((π * σ⁻¹) i) (1 : ℝ) := by
    constructor
    · intro hh
      funext i
      have := congrFun hh (σ⁻¹ i)
      simpa using this
    · intro hh
      funext i
      rw [hh]
      simp
  by_cases hh : h = fun i => Finsupp.single ((π * σ⁻¹) i) (1 : ℝ)
  · rw [if_pos (hiff.2 hh)]
    refine Eq.trans ?_ (congrArg _ (if_pos hh).symm)
    show ((Equiv.Perm.sign π : ℤˣ) : ℤ) =
      (Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign (π * σ⁻¹) : ℤˣ) : ℤ)
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, ← mul_assoc,
      mul_comm (Equiv.Perm.sign σ : ℤ), mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one]
  · rw [if_neg (mt hiff.1 hh)]
    refine Eq.trans ?_ (congrArg _ (if_neg hh).symm)
    rw [mul_zero]

/-- A list that starts with a basis vector and goes on with basis vectors is the list of basis
vectors of the indices. -/
theorem cons_single (m : Fin (n + 2)) (G : Fin (n + 1) → Fin (n + 2)) :
    (Fin.cons (Finsupp.single m (1 : ℝ)) (fun i => Finsupp.single (G i) (1 : ℝ)) :
        Fin (n + 2) → (Fin (n + 2) →₀ ℝ)) =
      fun i => Finsupp.single ((Fin.cons m G : Fin (n + 2) → Fin (n + 2)) i) (1 : ℝ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ, Fin.cons_succ]

/-- Among the lists that extend a list of `n + 1` distinct basis vectors by a basis vector in
front, only the one that starts with the missing basis vector has a nonzero sign. -/
theorem sum_listSign_cons {G : Fin (n + 1) → Fin (n + 2)} (hG : Function.Injective G)
    {m : Fin (n + 2)} (hm : m ∉ Set.range G) :
    ∑ m' : Fin (n + 2), listSign (Fin.cons (Finsupp.single m' (1 : ℝ))
        (fun i => Finsupp.single (G i) (1 : ℝ)) : Fin (n + 2) → (Fin (n + 2) →₀ ℝ)) =
      listSign fun i => Finsupp.single ((Fin.cons m G : Fin (n + 2) → Fin (n + 2)) i) (1 : ℝ) := by
  simp only [cons_single]
  refine Finset.sum_eq_single m (fun m' _ hm' => ?_) fun h => absurd (Finset.mem_univ m) h
  refine listSign_single_of_not_injective fun hinj => ?_
  have hsurj : Function.Surjective (Fin.cons m G : Fin (n + 2) → Fin (n + 2)) :=
    (Finite.injective_iff_bijective.1 (Fin.cons_injective_iff.2 ⟨hm, hG⟩)).2
  obtain ⟨j, hj⟩ := hsurj m'
  revert hj
  refine Fin.cases (fun hj => ?_) (fun i hi => ?_) j
  · rw [Fin.cons_zero] at hj
    exact hm' hj.symm
  · rw [Fin.cons_succ] at hi
    exact (Fin.cons_injective_iff.1 hinj).1 ⟨i, hi⟩

/-- The ordered `n`-simplices of `∂Δⁿ⁺¹` are the lists of `n + 1` distinct basis vectors. -/
theorem isOrderedFace_iff (f : Fin (n + 1) → (Fin (n + 2) →₀ ℝ)) :
    (stdSimplexBoundary (n + 1)).IsOrderedFace f ↔
      ∃ g : Fin (n + 1) → Fin (n + 2), Function.Injective g ∧
        f = fun i => Finsupp.single (g i) (1 : ℝ) := by
  constructor
  · rintro ⟨hinj, hf⟩
    obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hf
    have hmem : ∀ i, ∃ k, Finsupp.single k (1 : ℝ) = f i := fun i => by
      have hi : f i ∈ u.image fun k => Finsupp.single k (1 : ℝ) :=
        hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hi
      exact ⟨k, hk⟩
    choose g hg using hmem
    refine ⟨g, fun i j hij => hinj ?_, funext fun i => (hg i).symm⟩
    rw [← hg i, ← hg j, hij]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨single_one_injective.comp hg, ?_⟩
    have himg : Finset.univ.image (fun i => Finsupp.single (g i) (1 : ℝ)) =
        (Finset.univ.image g).image fun k => Finsupp.single k (1 : ℝ) := by
      rw [Finset.image_image]
      rfl
    rw [himg]
    refine (image_single_mem_faces_onFinsupp _ _).2 ⟨Finset.univ_nonempty.image g, fun hu => ?_⟩
    have hc := congrArg Finset.card hu
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin] at hc
    exact absurd hc (Nat.succ_ne_self _).symm

/-- Some index is missing from a list of `n + 1` indices out of `n + 2`. -/
theorem exists_notMem_range (g : Fin (n + 1) → Fin (n + 2)) : ∃ m, m ∉ Set.range g := by
  by_contra hcon
  have hsurj : Function.Surjective g := fun m => not_not.1 fun hm => hcon ⟨m, hm⟩
  have hc := Fintype.card_le_of_surjective g hsurj
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact absurd hc (Nat.not_succ_le_self _)

/-- The boundary orientation of `∂Δⁿ⁺¹`, induced from the simplex `⟨e₀, …, eₙ₊₁⟩` on its faces: a
list of `n + 1` distinct basis vectors gets the sign of the list of all `n + 2` basis vectors
that starts with the missing one and goes on with the given list. So the face opposite to `eₖ`
has the orientation `(-1)ᵏ ⟨e₀, …, eₖ₋₁, eₖ₊₁, …, eₙ₊₁⟩`. -/
def orientation (n : ℕ) : (stdSimplexBoundary (n + 1)).Orientation n where
  toFun f := ∑ m : Fin (n + 2),
    listSign (Fin.cons (Finsupp.single m (1 : ℝ)) f : Fin (n + 2) → (Fin (n + 2) →₀ ℝ))
  toFun_eq_zero f hf := by
    classical
    by_contra h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hcons := (ite_ne_right_iff.1 hπ).1
    refine hf ((isOrderedFace_iff f).2
      ⟨fun i => π i.succ, π.injective.comp (Fin.succ_injective _), funext fun i => ?_⟩)
    have hi := congrFun hcons i.succ
    rwa [Fin.cons_succ] at hi
  toFun_eq_one_or f hf := by
    obtain ⟨g, hg, rfl⟩ := (isOrderedFace_iff f).1 hf
    obtain ⟨m, hm⟩ := exists_notMem_range g
    rw [sum_listSign_cons hg hm]
    exact listSign_single_of_injective (Fin.cons_injective_iff.2 ⟨hm, hg⟩)
  toFun_comp_perm f σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcomp : (Fin.cons (Finsupp.single m (1 : ℝ)) (f ∘ σ) :
        Fin (n + 2) → (Fin (n + 2) →₀ ℝ)) =
          (Fin.cons (Finsupp.single m (1 : ℝ)) f : Fin (n + 2) → (Fin (n + 2) →₀ ℝ)) ∘
            Equiv.Perm.decomposeFin.symm (0, σ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero,
          Fin.cons_zero]
      · rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
          Equiv.refl_apply, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
    rw [hcomp, listSign_comp_perm, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  opposite a b g hab _ ha hb := by
    obtain ⟨Ga, hGa, hfa⟩ := (isOrderedFace_iff _).1 ha
    obtain ⟨Gb, hGb, hfb⟩ := (isOrderedFace_iff _).1 hb
    obtain ⟨α, γ, rfl⟩ : ∃ α γ, Ga = Fin.cons α γ :=
      ⟨Ga 0, Fin.tail Ga, (Fin.cons_self_tail Ga).symm⟩
    obtain ⟨β, γ', rfl⟩ : ∃ β γ', Gb = Fin.cons β γ' :=
      ⟨Gb 0, Fin.tail Gb, (Fin.cons_self_tail Gb).symm⟩
    have ha0 : a = Finsupp.single α (1 : ℝ) := by
      have h0 := congrFun hfa 0
      rwa [Fin.cons_zero, Fin.cons_zero] at h0
    have hb0 : b = Finsupp.single β (1 : ℝ) := by
      have h0 := congrFun hfb 0
      rwa [Fin.cons_zero, Fin.cons_zero] at h0
    obtain rfl : γ = γ' := funext fun i => by
      have h1 := congrFun hfa i.succ
      have h2 := congrFun hfb i.succ
      rw [Fin.cons_succ, Fin.cons_succ] at h1 h2
      exact single_one_injective (h1.symm.trans h2)
    have hne : β ≠ α := fun h => hab (by rw [ha0, hb0, h])
    have hGa' := Fin.cons_injective_iff.1 hGa
    have hGb' := Fin.cons_injective_iff.1 hGb
    have hbGa : β ∉ Set.range (Fin.cons α γ : Fin (n + 1) → Fin (n + 2)) := by
      rintro ⟨j, hj⟩
      revert hj
      refine Fin.cases (fun hj => ?_) (fun i hi => ?_) j
      · rw [Fin.cons_zero] at hj
        exact hne hj.symm
      · rw [Fin.cons_succ] at hi
        exact hGb'.1 ⟨i, hi⟩
    have haGb : α ∉ Set.range (Fin.cons β γ : Fin (n + 1) → Fin (n + 2)) := by
      rintro ⟨j, hj⟩
      revert hj
      refine Fin.cases (fun hj => ?_) (fun i hi => ?_) j
      · rw [Fin.cons_zero] at hj
        exact hne hj
      · rw [Fin.cons_succ] at hi
        exact hGa'.1 ⟨i, hi⟩
    rw [hfa, hfb, sum_listSign_cons hGa hbGa, sum_listSign_cons hGb haGb]
    have hswap : (fun i => Finsupp.single ((Fin.cons α (Fin.cons β γ : Fin (n + 1) → Fin (n + 2)) :
        Fin (n + 2) → Fin (n + 2)) i) (1 : ℝ)) =
          (fun i => Finsupp.single ((Fin.cons β (Fin.cons α γ : Fin (n + 1) → Fin (n + 2)) :
            Fin (n + 2) → Fin (n + 2)) i) (1 : ℝ)) ∘ Equiv.swap 0 1 := by
      funext i
      rw [Function.comp_apply]
      congr 1
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
      · rw [Equiv.swap_apply_left]
        rfl
      · rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, Equiv.swap_apply_right]
        rfl
      · have h1 : l.succ.succ ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one]
          exact fun h => Fin.succ_ne_zero l (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
        rfl
    rw [hswap, listSign_comp_perm, Equiv.Perm.sign_swap Fin.zero_ne_one, Units.val_neg,
      Units.val_one, neg_one_mul, neg_neg]

/-- The boundary orientation on the list `e_{π 1}, …, e_{π (n + 1)}` of the basis vectors other
than `e_{π 0}` is the sign of the permutation `π`. -/
theorem orientation_toFun_perm (π : Equiv.Perm (Fin (n + 2))) :
    (orientation n).toFun (fun i => Finsupp.single (π i.succ) (1 : ℝ)) =
      (Equiv.Perm.sign π : ℤ) := by
  have hinj : Function.Injective fun i : Fin (n + 1) => π i.succ :=
    π.injective.comp (Fin.succ_injective _)
  have hm : π 0 ∉ Set.range fun i : Fin (n + 1) => π i.succ := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i (π.injective hi)
  refine (sum_listSign_cons hinj hm).trans ?_
  have hcons : (Fin.cons (π 0) (fun i : Fin (n + 1) => π i.succ) : Fin (n + 2) → Fin (n + 2)) =
      π := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]
  rw [hcons]
  exact listSign_single π

/-- The boundary orientation on the increasing list of the basis vectors other than `eₖ` is
`(-1) ^ k`. -/
theorem orientation_toFun_succAbove (k : Fin (n + 2)) :
    (orientation n).toFun (fun i => Finsupp.single (k.succAbove i) (1 : ℝ)) = (-1) ^ (k : ℕ) := by
  have h := orientation_toFun_perm (Equiv.symm k.cycleRange)
  simp only [Fin.cycleRange_symm_succ] at h
  rw [h, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]

/-- The vertex of `∂Δⁿ⁺¹` with index `k`: the basis vector `Finsupp.single k 1`. -/
def vertex (k : Fin (n + 2)) : (stdSimplexBoundary (n + 1)).vertices :=
  ⟨Finsupp.single k 1, (single_mem_vertices_onFinsupp _ k).2
    ⟨Finset.singleton_nonempty k, fun h => by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      exact absurd hc (by omega)⟩⟩

/-- Every vertex of `∂Δⁿ⁺¹` is the vertex of exactly one index. -/
theorem vertex_bijective : Function.Bijective (vertex (n := n)) :=
  ⟨fun _ _ h => single_one_injective (congrArg Subtype.val h), fun v => by
    obtain ⟨k, -, hk⟩ := exists_single_eq_of_mem_vertices_onFinsupp v.2
    exact ⟨k, Subtype.ext hk⟩⟩

/-- The order of the vertices of `∂Δⁿ⁺¹` by their indices: `e₀ < e₁ < … < eₙ₊₁`. -/
abbrev vertexOrder (n : ℕ) : LinearOrder (stdSimplexBoundary (n + 1)).vertices :=
  LinearOrder.lift' (Equiv.ofBijective (vertex (n := n)) vertex_bijective).symm
    (Equiv.ofBijective (vertex (n := n)) vertex_bijective).symm.injective

/-- In the order by indices the vertices of `∂Δⁿ⁺¹` are ordered as their indices. -/
theorem vertex_lt_vertex {j k : Fin (n + 2)} :
    (vertexOrder n).lt (vertex j) (vertex k) ↔ j < k := by
  show (Equiv.ofBijective (vertex (n := n)) vertex_bijective).symm (vertex j) <
    (Equiv.ofBijective (vertex (n := n)) vertex_bijective).symm (vertex k) ↔ j < k
  rw [Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]

attribute [local instance] vertexOrder

/-- The `n`-simplex of `∂Δⁿ⁺¹` opposite to the vertex `k`: its vertices are all the others. -/
def facet (k : Fin (n + 2)) : (stdSimplexBoundary (n + 1)).Simplices n :=
  ⟨Finset.univ.map ⟨fun i => vertex (k.succAbove i), fun _ _ h =>
      Fin.succAbove_right_injective (vertex_bijective.1 h)⟩, by
    have hface := ((isOrderedFace_iff _).2 ⟨k.succAbove, Fin.succAbove_right_injective, rfl⟩).2
    rw [Finset.map_map, Finset.map_eq_image]
    exact hface, by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

/-- The vertices of the simplex opposite to the vertex `k`, in increasing order, are the vertices
with the indices other than `k` in increasing order. -/
theorem orderEmbOfFin_facet (k : Fin (n + 2)) (i : Fin (n + 1)) :
    (facet k).1.orderEmbOfFin (facet k).2.2 i = vertex (k.succAbove i) := by
  have h := Finset.orderEmbOfFin_unique (facet k).2.2 (f := fun i => vertex (k.succAbove i))
    (fun x => Finset.mem_map_of_mem _ (Finset.mem_univ x))
    (fun _ _ hab => vertex_lt_vertex.2 (Fin.strictMono_succAbove k hab))
  exact (congrFun h i).symm

/-- The increasing list of the vertices of the simplex opposite to the vertex `k`, as a list of
vectors, is the list of the basis vectors with the indices other than `k` in increasing
order. -/
theorem coe_orderEmbOfFin_facet (k : Fin (n + 2)) :
    (fun i => ((facet k).1.orderEmbOfFin (facet k).2.2 i : Fin (n + 2) →₀ ℝ)) =
      fun i => Finsupp.single (k.succAbove i) (1 : ℝ) :=
  funext fun i => by
    rw [orderEmbOfFin_facet]
    rfl

/-- The boundary orientation on the increasing list of the vertices of the simplex opposite to
the vertex `k` is `(-1) ^ k`. -/
theorem orientation_toFun_orderEmbOfFin_facet (k : Fin (n + 2)) :
    (orientation n).toFun (fun i => ((facet k).1.orderEmbOfFin (facet k).2.2 i :
      Fin (n + 2) →₀ ℝ)) = (-1) ^ (k : ℕ) :=
  (congrArg (orientation n).toFun (coe_orderEmbOfFin_facet k)).trans
    (orientation_toFun_succAbove k)

/-- The vertices of the simplex opposite to the vertex `k` are the vertices other than `k`. -/
theorem vertex_mem_facet {j k : Fin (n + 2)} : vertex j ∈ (facet k).1 ↔ j ≠ k := by
  constructor
  · intro hj
    obtain ⟨l, -, hl⟩ := Finset.mem_map.1 hj
    rw [← vertex_bijective.1 hl]
    exact Fin.succAbove_ne k l
  · intro hj
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
    rw [← hl]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ l)

end

end Geometry.SimplicialComplex.stdSimplexBoundary
