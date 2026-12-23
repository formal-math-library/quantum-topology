import Canon.MatrixFactorization.Equivariant.Morphism

/-!
# Projections that forget one copy of the Borel subgroup

A projection of spaces forgets one copy of the Borel subgroup and projects a product, of its target
and a fibre, to the first factor.  A form on the source is then the same as a form on the target
with values in forms on the fibre in the generators of that copy.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The inclusion of one copy as the copy `k`. -/
def innerCopy (k : Fin (ℓ + 1)) : Fin 1 ↪o Fin (ℓ + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => k) (Subsingleton.strictMono _)

namespace Root

/-- The roots outside the copy `k`. -/
abbrev outer (k : Fin (ℓ + 1)) : Root n ℓ ↪ Root n (ℓ + 1) :=
  Root.mapCopy (Fin.succAboveOrderEmb k)

/-- The roots of the copy `k`. -/
abbrev inner (k : Fin (ℓ + 1)) : Root n 1 ↪ Root n (ℓ + 1) :=
  Root.mapCopy (innerCopy k)

variable (k : Fin (ℓ + 1))

theorem outer_ne_inner (a : Root n ℓ) (b : Root n 1) : outer k a ≠ inner k b := fun h =>
  Fin.succAbove_ne k a.copy (congrArg Root.copy h)

theorem exists_outer_or_inner (c : Root n (ℓ + 1)) :
    (∃ a, outer k a = c) ∨ ∃ b, inner k b = c := by
  obtain ⟨j, i, l, h⟩ := c
  cases j using Fin.succAboveCases k with
  | x => exact Or.inr ⟨⟨0, i, l, h⟩, rfl⟩
  | p j => exact Or.inl ⟨⟨j, i, l, h⟩, rfl⟩

/-- A set of roots outside the copy `k` and one inside, as a set of roots. -/
def join (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) : Finset (Root n (ℓ + 1)) :=
  U.map (outer k) ∪ V.map (inner k)

/-- The part of a set of roots outside the copy `k`. -/
def outerPart (T : Finset (Root n (ℓ + 1))) : Finset (Root n ℓ) :=
  Finset.univ.filter fun a => outer k a ∈ T

/-- The part of a set of roots in the copy `k`. -/
def innerPart (T : Finset (Root n (ℓ + 1))) : Finset (Root n 1) :=
  Finset.univ.filter fun b => inner k b ∈ T

theorem disjoint_outer_inner (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    Disjoint (U.map (outer k)) (V.map (inner k)) := by
  rw [Finset.disjoint_left]
  intro c hU hV
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hU
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hV
  exact outer_ne_inner k a b hb.symm

theorem outer_mem_join {a : Root n ℓ} {U : Finset (Root n ℓ)} {V : Finset (Root n 1)} :
    outer k a ∈ join k U V ↔ a ∈ U := by
  rw [join, Finset.mem_union, Finset.mem_map']
  refine or_iff_left fun h => ?_
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
  exact outer_ne_inner k a b hb.symm

theorem inner_mem_join {b : Root n 1} {U : Finset (Root n ℓ)} {V : Finset (Root n 1)} :
    inner k b ∈ join k U V ↔ b ∈ V := by
  rw [join, Finset.mem_union, Finset.mem_map']
  refine or_iff_right fun h => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
  exact outer_ne_inner k a b ha

@[simp] theorem outerPart_join (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    outerPart k (join k U V) = U := by
  ext a
  simp [outerPart, outer_mem_join]

@[simp] theorem innerPart_join (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    innerPart k (join k U V) = V := by
  ext b
  simp [innerPart, inner_mem_join]

@[simp] theorem join_parts (T : Finset (Root n (ℓ + 1))) :
    join k (outerPart k T) (innerPart k T) = T := by
  ext c
  rcases exists_outer_or_inner k c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp [outer_mem_join, outerPart]
  · simp [inner_mem_join, innerPart]

/-- The sign of writing the monomial of `U` before that of `V`. -/
def joinSign (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) : ℂ :=
  Forms.shuffle (U.map (outer k)) (V.map (inner k))

@[simp] theorem joinSign_empty (V : Finset (Root n 1)) :
    joinSign (ℓ := ℓ) k ∅ V = 1 := by
  simp [joinSign]

@[simp] theorem joinSign_mul_self (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    joinSign k U V * joinSign k U V = 1 :=
  Forms.shuffle_mul_self _ _

theorem card_join (U : Finset (Root n ℓ)) (V : Finset (Root n 1)) :
    (join k U V).card = U.card + V.card := by
  rw [join, Finset.card_union_of_disjoint (disjoint_outer_inner k U V), Finset.card_map,
    Finset.card_map]

end Root

namespace BorelSpace

/-- A projection of spaces: a map that forgets the copy `copy` of the Borel subgroup, as `π₁₂`,
`π₂₃` and `π₁₃ : 𝒳_3 → 𝒳_2` do, with a splitting.  The source is the product of the target and a
fibre, with the action of `G × B^(ℓ+1) × T_sc` on both factors and with the regular functions of a
product, the tensor product of those of the two factors (`MatrixFactorization.prodRingEquiv`), and
the map is the projection to the first factor.  The forgotten copy does not move the points of the
target, so the derived quotient by it is one of the functions on the fibre alone.  The copies that
are kept may move the points of the fibre.

A projection `𝒳_(ℓ+1) → 𝒳_ℓ` forgets a copy of `G × 𝔫`, up to an automorphism of `𝒳_ℓ`
(`FurtherNotions.OblomkovRozansky.exists_eq_forgetCopy`).

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the projections `π₁₂, π₂₃, π₁₃`
See more: oblomkov-rozansky-knot-homology-sheaves p.48, the projection `π₁₃°` of the slices, whose fibre is moved by a copy that is kept
See more: oblomkov-rozansky-knot-homology-sheaves p.80, the factors of the ring of functions along the projection `π̄₁₃`
Convention: any spaces in place of `𝒳_3` and `𝒳_2`, and any space with an action of `G × B^(ℓ+1) × T_sc` in place of the fibre `G × 𝔫`; the splitting is part of the data. From `𝒳_3` to `𝒳_2` there are only `π₁₂`, `π₂₃` and `π₁₃` (`OblomkovRozansky.forgetCopy`), up to automorphisms of `𝒳_2` (proved). -/
structure Projection (S' : BorelSpace G R₀ n (ℓ + 1)) (S : BorelSpace G R₀ n ℓ) extends
    toMap : Morphism S' S where
  /-- The copy that is forgotten. -/
  copy : Fin (ℓ + 1)
  /-- The fibre. -/
  fibre : BorelSpace G R₀ n (ℓ + 1)
  /-- The source as a product. -/
  equiv : S'.Point ≃ S.Point × fibre.Point
  equiv_smul : ∀ (h : EquivGroup G n (ℓ + 1)) (z : S'.Point),
    equiv (h • z) =
      (restrictHom G n (Fin.succAboveOrderEmb copy) h • (equiv z).1, h • (equiv z).2)
  ring_iff : ∀ a, a ∈ S'.ring ↔ (fun p => a (equiv.symm p)) ∈ prodRing S.ring fibre.ring
  toFun := fun z => (equiv z).1
  copies := Fin.succAboveOrderEmb copy
  toFun_eq : ∀ z, toFun z = (equiv z).1 := by intro z; rfl
  copies_eq : copies = Fin.succAboveOrderEmb copy := by rfl
  regular := fun _ ha => (ring_iff _).2 (by simpa [toFun_eq] using fst_mem_prodRing ha)
  map_smul := fun h z => by rw [toFun_eq, toFun_eq, equiv_smul, copies_eq]

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem mem_ring_of_mem_prodRing {a : S.Point × P.fibre.Point → ℂ}
    (ha : a ∈ prodRing S.ring P.fibre.ring) : (fun z => a (P.equiv z)) ∈ S'.ring :=
  (P.ring_iff _).2 (by simpa using ha)

/-- The map of a projection, written out by its splitting. -/
def toMorphism : Morphism S' S where
  toFun z := (P.equiv z).1
  copies := Fin.succAboveOrderEmb P.copy
  regular _ ha := P.mem_ring_of_mem_prodRing (fst_mem_prodRing ha)
  map_smul h z := by rw [P.equiv_smul]

theorem toMap_eq_toMorphism : P.toMap = P.toMorphism := by
  obtain ⟨⟨f, c, _, _⟩, k, F, e, _, _, hf, hc⟩ := P
  obtain rfl : f = fun z => (e z).1 := funext hf
  obtain rfl : c = Fin.succAboveOrderEmb k := hc
  rfl

theorem equiv_symm_smul (h : EquivGroup G n (ℓ + 1)) (x : S.Point) (y : P.fibre.Point) :
    h • P.equiv.symm (x, y) =
      P.equiv.symm (restrictHom G n (Fin.succAboveOrderEmb P.copy) h • x, h • y) := by
  apply P.equiv.injective
  rw [P.equiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A form on the target with values in forms on the fibre, as a form on the source. -/
def flatten (m : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) :
    Finset (Root n (ℓ + 1)) → S'.Point → W :=
  fun T z => Root.joinSign P.copy (Root.outerPart P.copy T) (Root.innerPart P.copy T) •
    m (Root.outerPart P.copy T) (P.equiv z).1 (Root.innerPart P.copy T) (P.equiv z).2

/-- A form on the source as a form on the target with values in forms on the fibre. -/
def unflatten (m : Finset (Root n (ℓ + 1)) → S'.Point → W) :
    Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W :=
  fun U x V y => Root.joinSign P.copy U V • m (Root.join P.copy U V) (P.equiv.symm (x, y))

@[simp] theorem flatten_unflatten (m : Finset (Root n (ℓ + 1)) → S'.Point → W) :
    P.flatten (P.unflatten m) = m := by
  funext T z
  simp [flatten, unflatten, smul_smul]

@[simp] theorem unflatten_flatten
    (m : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) :
    P.unflatten (P.flatten m) = m := by
  funext U x V y
  simp [flatten, unflatten, smul_smul]

theorem flatten_add (m m' : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) :
    P.flatten (m + m') = P.flatten m + P.flatten m' := by
  funext T z
  simp [flatten]

theorem flatten_smul (c : ℂ)
    (m : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) :
    P.flatten (c • m) = c • P.flatten m := by
  funext T z
  simp [flatten, smul_comm c]

@[simp] theorem flatten_zero :
    P.flatten (0 : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) = 0 := by
  funext T z
  simp [flatten]

/-- Flattening is linear over the scalar forms of the target. -/
theorem flatten_scalarMul (α : Finset (Root n ℓ) → S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) :
    P.flatten (Forms.scalarMul α m) =
      Forms.scalarMul (P.toMorphism.comap α) (P.flatten m) := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  have he := Root.mapCopy_strictMono (n := n) (Fin.succAboveOrderEmb P.copy)
  have hpow : (U.map (Root.outer P.copy)).powerset =
      U.powerset.map ⟨Finset.map (Root.outer P.copy), Finset.map_injective _⟩ := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.subset_map_iff]
    exact ⟨fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩, fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩⟩
  simp only [flatten, Forms.scalarMul, Forms.mul, Root.outerPart_join, Root.innerPart_join,
    Finset.sum_apply, Finset.smul_sum, Forms.id_pow, LinearMap.lsmul_apply, Pi.smul_apply]
  rw [← Finset.sum_subset (s₁ := (U.map (Root.outer P.copy)).powerset)
      (s₂ := (Root.join P.copy U V).powerset) (Finset.powerset_mono.2 Finset.subset_union_left)
      fun A hA hA' => ?_, hpow, Finset.sum_map]
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hAU := Finset.mem_powerset.1 hA
    have hsd : Root.join P.copy U V \ A.map (Root.outer P.copy) =
        Root.join P.copy (U \ A) V := by
      rw [Root.join, Root.join, Finset.union_sdiff_distrib, Finset.map_sdiff,
        Finset.sdiff_eq_self_of_disjoint (Root.disjoint_outer_inner P.copy A V).symm]
    simp only [Function.Embedding.coeFn_mk, hsd, Root.outerPart_join, Root.innerPart_join,
      Morphism.comap, smul_smul]
    rw [show A.map (Root.outer P.copy) = A.map (Root.mapCopy P.toMorphism.copies) from rfl,
      Forms.comap_apply_map]
    congr 1
    show _ = Forms.shuffle (A.map (Root.outer P.copy))
      (Root.join P.copy (U \ A) V) * (α A (P.equiv z).1 * Root.joinSign P.copy (U \ A) V)
    have hU : U.map (Root.outer P.copy) =
        A.map (Root.outer P.copy) ∪ (U \ A).map (Root.outer P.copy) := by
      rw [← Finset.map_union, Finset.union_sdiff_of_subset hAU]
    rw [Root.joinSign, Root.joinSign, Root.join, hU, Forms.shuffle_union_left
        ((Finset.disjoint_map _).2 Finset.disjoint_sdiff),
      Forms.shuffle_union_right _ (Root.disjoint_outer_inner P.copy (U \ A) V),
      Forms.shuffle_map he]
    ring
  · have : ∀ B : Finset (Root n ℓ), A ≠ B.map (Root.outer P.copy) := by
      rintro B rfl
      refine hA' (Finset.mem_powerset.2 fun c hc => ?_)
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hc
      exact Finset.mem_map_of_mem _
        ((Root.outer_mem_join P.copy).1 (Finset.mem_powerset.1 hA hc))
    rw [Morphism.comap, Forms.comap_apply_of_forall_ne (e := Root.mapCopy P.toMorphism.copies) _ _
      this]
    simp

end Projection

end BorelSpace

end MatrixFactorization
