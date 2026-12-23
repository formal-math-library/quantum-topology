/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.WeightedCechColumns

/-!
# Coordinates on a column

Over a set `A` of base indices let the module have coordinates in copies of a module over a second
ring, in which the product of `A` is invertible: the coordinates of an element vanish outside
finitely many labels, every such family of vectors comes, up to that product, from the module, and
what has no coordinates is killed by a power of the product.  Then the sections on the union of `A`
and a set of further indices are the families, with finitely many labels, of sections of the
second module, and the leading differential of the column is, up to the sign `(-1)^|A|`, the Čech
differential of the further indices in each coordinate.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `LocalizedCech.WeightedModule.IsCoordinates`: coordinates over a set of base indices.
* `LocalizedCech.WeightedModule.IsCoordinates.coord`: those of the sections.

## Main results

* `LocalizedCech.WeightedModule.IsCoordinates.columnCoord_leadingOn`: the leading differential.
* `LocalizedCech.WeightedModule.IsCoordinates.exists_columnCoord_eq`,
  `LocalizedCech.WeightedModule.IsCoordinates.eq_zero_of_columnCoord`: columns are families.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι β : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ}
  {δ : Γ →* ℂˣ} (M : WeightedModule χ δ) {κ : Type*} {R : Type*} [CommRing R] {V : Type*}
  [AddCommGroup V] [Module R V]

/-- Coordinates of a module in copies of a module over a second ring, over the product of `A`. -/
structure IsCoordinates (A : Finset ι) (ψ : MvPolynomial ι ℂ →+* R)
    (p : M.carrier →+ (κ → V)) : Prop where
  map_smul : ∀ q m, p (q • m) = ψ q • p m
  isUnit : IsUnit (ψ (indexProd A))
  finite : ∀ m, ∃ S : Finset κ, ∀ c ∉ S, p m c = 0
  exists_eq : ∀ (S : Finset κ) (v : κ → V), (∀ c ∉ S, v c = 0) →
    ∃ (n : ℕ) (m : M.carrier), p m = ψ (indexProd A) ^ n • v
  exists_smul_eq_zero : ∀ m, p m = 0 → ∃ n : ℕ, indexProd A ^ n • m = 0

variable {M} {A : Finset ι} {ψ : MvPolynomial ι ℂ →+* R} {p : M.carrier →+ (κ → V)}
  (h : M.IsCoordinates A ψ p) [LinearOrder β] (eB : β ↪o ι) {N : Finset β → Type*}
  [∀ K, AddCommGroup (N K)] [∀ K, Module R (N K)] (φ : ∀ K, V →ₗ[R] N K)
  [∀ K, IsLocalizedModule (Submonoid.powers (∏ b ∈ K, ψ (X (eB b)))) (φ K)]

/-- The union of the base set and further indices. -/
abbrev columnSet (A : Finset ι) (eB : β ↪o ι) (K : Finset β) : Finset ι :=
  A ∪ K.map eB.toEmbedding

theorem indexProd_columnSet (hd : ∀ b, eB b ∉ A) (K : Finset β) :
    ψ (indexProd (columnSet A eB K)) = ψ (indexProd A) * ∏ b ∈ K, ψ (X (eB b)) := by
  rw [indexProd, Finset.prod_union (Finset.disjoint_left.2 fun a ha hb => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
    exact hd b ha)]
  simp [Finset.prod_map]

include h φ in
/-- The product of a union acts invertibly on the families of sections. -/
theorem IsCoordinates.bijective_smul (hd : ∀ b, eB b ∉ A) (K : Finset β) (n : ℕ) :
    Function.Bijective fun y : κ → N K => ψ (indexProd (columnSet A eB K)) ^ n • y := by
  have h₁ : IsUnit (algebraMap R (Module.End R (N K))
      (ψ (indexProd (columnSet A eB K)) ^ n)) := by
    rw [indexProd_columnSet eB hd, mul_pow, map_mul]
    exact ((h.isUnit.pow n).map _).mul (IsLocalizedModule.map_units (φ K)
      (⟨_, n, rfl⟩ : Submonoid.powers (∏ b ∈ K, ψ (X (eB b)))))
  have h₂ := (Module.End.isUnit_iff _).1 h₁
  exact ⟨fun y y' hyy => funext fun c => h₂.1 (congrFun hyy c),
    fun y => ⟨fun c => (h₂.2 (y c)).choose, funext fun c => (h₂.2 (y c)).choose_spec⟩⟩

/-- The coordinates of a section. -/
def IsCoordinates.coord (hd : ∀ b, eB b ∉ A) (K : Finset β) :
    M.Local (columnSet A eB K) →+ (κ → N K) :=
  letI : Module (MvPolynomial ι ℂ) (κ → N K) := Module.compHom _ ψ
  (LocalizedModule.lift (Submonoid.powers (indexProd (columnSet A eB K)))
    (show M.carrier →ₗ[MvPolynomial ι ℂ] (κ → N K) from
      { toFun := fun m c => φ K (p m c)
        map_add' := fun m m' => funext fun c => by simp [map_add]
        map_smul' := fun q m => funext fun c => by
          show φ K (p (q • m) c) = ψ q • φ K (p m c)
          rw [h.map_smul, Pi.smul_apply, _root_.map_smul] })
    fun x => by
      obtain ⟨_, n, rfl⟩ := x
      refine (Module.End.isUnit_iff _).2 ?_
      have e : ∀ y : κ → N K, (algebraMap (MvPolynomial ι ℂ) (Module.End (MvPolynomial ι ℂ)
          (κ → N K)) (indexProd (columnSet A eB K) ^ n)) y =
            ψ (indexProd (columnSet A eB K)) ^ n • y := fun y => by
        rw [Module.algebraMap_end_apply, ← map_pow]
        rfl
      rw [show ⇑((algebraMap (MvPolynomial ι ℂ) (Module.End (MvPolynomial ι ℂ) (κ → N K)))
          (indexProd (columnSet A eB K) ^ n)) = _ from funext e]
      exact h.bijective_smul eB φ hd K n).toAddMonoidHom

variable (hd : ∀ b, eB b ∉ A)

theorem IsCoordinates.coord_smul (K : Finset β) (q : MvPolynomial ι ℂ)
    (x : M.Local (columnSet A eB K)) : h.coord eB φ hd K (q • x) = ψ q • h.coord eB φ hd K x := by
  let : Module (MvPolynomial ι ℂ) (κ → N K) := Module.compHom _ ψ
  delta coord
  rw [LinearMap.toAddMonoidHom_coe, _root_.map_smul]
  rfl

theorem IsCoordinates.coord_toLocal (K : Finset β) (m : M.carrier) :
    h.coord eB φ hd K (M.toLocal _ m) = fun c => φ K (p m c) := by
  let : Module (MvPolynomial ι ℂ) (κ → N K) := Module.compHom _ ψ
  delta coord
  rw [LinearMap.toAddMonoidHom_coe, LocalizedModule.mkLinearMap_apply, LocalizedModule.lift_mk]
  refine (Module.End.algebraMap_isUnit_inv_apply_eq_iff (R := MvPolynomial ι ℂ) _ _ _ _).2 ?_
  exact (one_smul (MvPolynomial ι ℂ) _).symm

theorem IsCoordinates.smul_pow_coord {K : Finset β} {n : ℕ} {x : M.Local (columnSet A eB K)}
    {m : M.carrier} (hx : indexProd (columnSet A eB K) ^ n • x = M.toLocal _ m) :
    ψ (indexProd (columnSet A eB K)) ^ n • h.coord eB φ hd K x = fun c => φ K (p m c) := by
  rw [← map_pow, ← h.coord_smul, hx, h.coord_toLocal]

theorem IsCoordinates.coord_injective (K : Finset β) :
    Function.Injective (h.coord eB φ hd K) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, m, hm⟩ := exists_smul_pow_eq_toLocal M x
  have h₁ := h.smul_pow_coord eB φ hd hm
  rw [hx, smul_zero] at h₁
  have h₂ : ∀ c, ∃ l : ℕ, (∏ b ∈ K, ψ (X (eB b))) ^ l • p m c = 0 := fun c => by
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (∏ b ∈ K, ψ (X (eB b)))) (φ K)).1 (congrFun h₁ c).symm
    exact ⟨l, hl⟩
  choose l hl using h₂
  obtain ⟨L, hL⟩ : ∃ L : ℕ, p (indexProd (K.map eB.toEmbedding) ^ L • m) = 0 := by
    obtain ⟨S, hS⟩ := h.finite m
    refine ⟨S.sup l, funext fun c => ?_⟩
    rw [h.map_smul, Pi.smul_apply]
    by_cases hc : c ∈ S
    · rw [map_pow, indexProd, Finset.prod_map, map_prod ψ,
        ← Nat.sub_add_cancel (Finset.le_sup (f := l) hc), pow_add, mul_smul]
      exact (congrArg _ (hl c)).trans (smul_zero _)
    · rw [hS c hc, smul_zero]
      rfl
  obtain ⟨l₀, hl₀⟩ := h.exists_smul_eq_zero _ hL
  refine M.smul_pow_injective _ n ?_
  show indexProd _ ^ n • x = indexProd _ ^ n • 0
  rw [smul_zero, hm, IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (indexProd (columnSet A eB K)))]
  refine ⟨⟨_, L + l₀, rfl⟩, ?_⟩
  show indexProd (columnSet A eB K) ^ (L + l₀) • m = 0
  rw [show indexProd (columnSet A eB K) ^ (L + l₀) =
      ((indexProd A ^ L * indexProd (K.map eB.toEmbedding) ^ l₀) * indexProd A ^ l₀) *
        indexProd (K.map eB.toEmbedding) ^ L from by
    rw [indexProd, Finset.prod_union (Finset.disjoint_left.2 fun a ha hb => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
      exact hd b ha)]
    ring, mul_smul, mul_smul, hl₀, smul_zero]

theorem IsCoordinates.exists_coord_eq (K : Finset β) (S : Finset κ) (y : κ → N K)
    (hy₀ : ∀ c ∉ S, y c = 0) : ∃ x, h.coord eB φ hd K x = y := by
  classical
  have hy : ∀ c, ∃ (n : ℕ) (v : V), (∏ b ∈ K, ψ (X (eB b))) ^ n • y c = φ K v := fun c => by
    obtain ⟨⟨v, ⟨_, n, rfl⟩⟩, e⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (∏ b ∈ K, ψ (X (eB b)))) (φ K) (y c)
    exact ⟨n, v, e⟩
  choose n v hv using hy
  set L := S.sup n with hL
  obtain ⟨l, m, hm⟩ := h.exists_eq S
    (fun c => if c ∈ S then (∏ b ∈ K, ψ (X (eB b))) ^ (L - n c) • v c else 0)
    fun c hc => if_neg hc
  -- a numerator over a power of the product of the union
  obtain ⟨x, hx⟩ := M.exists_smul_pow_eq (columnSet A eB K) (L + l)
    ((indexProd A ^ L * indexProd (K.map eB.toEmbedding) ^ l) • m)
  refine ⟨x, (h.bijective_smul eB φ hd K (L + l)).1 ?_⟩
  refine (h.smul_pow_coord eB φ hd hx).trans (funext fun c => ?_)
  rw [h.map_smul, Pi.smul_apply, hm, Pi.smul_apply, smul_smul]
  show _ = ψ (indexProd (columnSet A eB K)) ^ (L + l) • y c
  by_cases hc : c ∈ S
  swap
  · rw [if_neg hc, hy₀ c hc, smul_zero, map_zero, smul_zero]
  rw [if_pos hc, smul_smul, _root_.map_smul, ← hv c, smul_smul]
  rw [indexProd_columnSet eB hd, indexProd, indexProd, Finset.prod_map]
  congr 1
  have hc' : n c + (L - n c) = L := Nat.add_sub_cancel' (Finset.le_sup hc)
  simp only [map_mul, map_pow, map_prod, mul_pow, RelEmbedding.coe_toEmbedding]
  obtain ⟨u, hu⟩ : ∃ u, u = L - n c := ⟨_, rfl⟩
  rw [← hu] at hc' ⊢
  rw [← hc']
  ring

/-- The coordinates of a section vanish outside finitely many labels. -/
theorem IsCoordinates.exists_coord_eq_zero (K : Finset β) (x : M.Local (columnSet A eB K)) :
    ∃ S : Finset κ, ∀ c ∉ S, h.coord eB φ hd K x c = 0 := by
  classical
  obtain ⟨n, m, hm⟩ := exists_smul_pow_eq_toLocal M x
  obtain ⟨S, hS⟩ := h.finite m
  refine ⟨S, fun c hc => congrFun ((h.bijective_smul eB φ hd K n).1
    (a₁ := fun c' => if c' = c then h.coord eB φ hd K x c else 0) (a₂ := 0)
    (funext fun c' => ?_)) c |> (by simpa using ·)⟩
  simp only [Pi.smul_apply, Pi.zero_apply, smul_zero]
  split_ifs with hcc
  · exact (congrFun (h.smul_pow_coord eB φ hd hm) c).trans (by rw [hS c hc, map_zero])
  · exact smul_zero _

/-- Restrictions commute with the coordinates. -/
theorem IsCoordinates.coord_restrict {K K' : Finset β} (hK : K ⊆ K')
    (x : M.Local (columnSet A eB K)) (c : κ) :
    h.coord eB φ hd K' (restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal
        (columnSet A eB K) (columnSet A eB K') x) c =
      restrict (fun b => ψ (X (eB b))) φ K K' (h.coord eB φ hd K x c) := by
  have hsub : columnSet A eB K ⊆ columnSet A eB K' :=
    Finset.union_subset_union subset_rfl (Finset.map_subset_map.2 hK)
  obtain ⟨n, m, hm⟩ := exists_smul_pow_eq_toLocal M x
  have h₁ : IsUnit (algebraMap R (Module.End R (N K'))
      (ψ (indexProd (columnSet A eB K)) ^ n)) := by
    rw [indexProd_columnSet eB hd, mul_pow, map_mul]
    exact ((h.isUnit.pow n).map _).mul (isUnit_prod_of_subset (fun b => ψ (X (eB b))) φ hK
      (⟨_, n, rfl⟩ : Submonoid.powers (∏ b ∈ K, ψ (X (eB b)))))
  refine ((Module.End.isUnit_iff _).1 h₁).1 ?_
  simp only [Module.algebraMap_end_apply]
  rw [← Pi.smul_apply, ← map_pow ψ, ← h.coord_smul, ← _root_.map_smul, hm,
    restrict_apply _ _ hsub, h.coord_toLocal, map_pow ψ, ← _root_.map_smul, ← Pi.smul_apply,
    h.smul_pow_coord eB φ hd hm, restrict_apply _ _ hK]

/-- An endomorphism that is one in each coordinate. -/
theorem IsCoordinates.coord_localEnd {D : Module.End (MvPolynomial ι ℂ) M.carrier}
    {D' : Module.End R V} (hD : ∀ m c, p (D m) c = D' (p m c)) (K : Finset β)
    (x : M.Local (columnSet A eB K)) (c : κ) :
    h.coord eB φ hd K
        (localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (columnSet A eB K) D x) c =
      localEnd (fun b => ψ (X (eB b))) φ K D' (h.coord eB φ hd K x c) := by
  obtain ⟨n, m, hm⟩ := exists_smul_pow_eq_toLocal M x
  refine congrFun ((h.bijective_smul eB φ hd K n).1 (a₂ := fun c =>
    localEnd (fun b => ψ (X (eB b))) φ K D' (h.coord eB φ hd K x c)) (funext fun c => ?_)) c
  simp only [Pi.smul_apply]
  rw [← Pi.smul_apply, ← map_pow ψ, ← h.coord_smul, ← _root_.map_smul, hm, localEnd_apply,
    h.coord_toLocal, map_pow ψ, ← _root_.map_smul, ← Pi.smul_apply,
    h.smul_pow_coord eB φ hd hm, localEnd_apply]
  beta_reduce
  rw [hD]

/-- The families of sections of a cochain on a column. -/
def IsCoordinates.columnCoord (x : M.Cochain) (c : κ) : ∀ K, N K := fun K =>
  h.coord eB φ hd K (x (columnSet A eB K)) c

theorem IsCoordinates.columnCoord_apply (x : M.Cochain) (c : κ) (K : Finset β) :
    h.columnCoord eB φ hd x c K = h.coord eB φ hd K (x (columnSet A eB K)) c :=
  rfl

variable [Fintype β] {I : Finset ι} (hAI : A ⊆ I) (hA : A.Nonempty)
  (hI : ∀ i ∈ I, ∀ b, i < eB b)

include hI in
omit [Fintype β] in
theorem disjoint_base (b : β) : eB b ∉ I := fun hb => lt_irrefl _ (hI _ hb b)

include hAI hA hI in
/-- The sets of a column are the unions with nonempty sets of further indices. -/
theorem mem_columnSets_iff {J : Finset ι} :
    J ∈ columnSets I (univ.map eB.toEmbedding) A ↔
      ∃ K : Finset β, K.Nonempty ∧ J = columnSet A eB K := by
  constructor
  · rintro ⟨⟨hJ, hJI, -⟩, hJA⟩
    obtain ⟨K, -, hK⟩ := Finset.subset_map_iff.1
      (Finset.inter_subset_right : J ∩ univ.map eB.toEmbedding ⊆ _)
    refine ⟨K, ?_, ?_⟩
    · obtain ⟨a, ha, haI⟩ := Finset.not_subset.1 hJI
      rw [← Finset.map_nonempty (f := eB.toEmbedding), ← hK]
      exact ⟨a, Finset.mem_inter.2 ⟨ha, (Finset.mem_union.1 (hJ ha)).resolve_left haI⟩⟩
    · rw [columnSet, ← hK, ← hJA, ← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.2 hJ).symm
  · rintro ⟨K, ⟨b, hb⟩, rfl⟩
    refine ⟨⟨Finset.union_subset_union hAI (Finset.map_subset_map.2 (Finset.subset_univ K)),
      fun hsub => disjoint_base eB hI b (hsub (Finset.mem_union_right _
        (Finset.mem_map_of_mem eB.toEmbedding hb))), fun hsub => ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨b', -, hb'⟩ := Finset.mem_map.1 (hsub (Finset.mem_union_left _ ha))
      exact disjoint_base eB hI b' (hb' ▸ hAI ha)
    · rw [columnSet, Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hAI,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 fun a ha haI => ?_),
        Finset.union_empty]
      obtain ⟨b', -, rfl⟩ := Finset.mem_map.1 ha
      exact disjoint_base eB hI b' haI

include hAI hA hI in
/-- A cochain on a column is zero if its families are. -/
theorem IsCoordinates.eq_zero_of_columnCoord {x : M.Cochain}
    (hx : ∀ J ∉ columnSets I (univ.map eB.toEmbedding) A, x J = 0)
    (h0 : ∀ c, ∀ K : Finset β, K.Nonempty → h.columnCoord eB φ hd x c K = 0) : x = 0 := by
  funext J
  by_cases hJ : J ∈ columnSets I (univ.map eB.toEmbedding) A
  swap
  · exact hx J hJ
  obtain ⟨K, hK, rfl⟩ := (mem_columnSets_iff eB hAI hA hI).1 hJ
  exact h.coord_injective eB φ hd K ((funext fun c => h0 c K hK).trans (map_zero _).symm)

include hAI hA hI in
/-- Families are those of a cochain on the column. -/
theorem IsCoordinates.exists_columnCoord_eq (S : Finset κ) (y : κ → ∀ K, N K)
    (hy : ∀ c ∉ S, y c = 0) :
    ∃ x : M.Cochain, (∀ J ∉ columnSets I (univ.map eB.toEmbedding) A, x J = 0) ∧
      ∀ c, ∀ K : Finset β, K.Nonempty → h.columnCoord eB φ hd x c K = y c K := by
  classical
  choose v hv using fun K =>
    h.exists_coord_eq eB φ hd K S (fun c => y c K) fun c hc => congrFun (hy c hc) K
  refine ⟨∑ K ∈ univ.filter Finset.Nonempty, Pi.single (columnSet A eB K) (v K), fun J hJ => ?_,
    fun c K hK => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun K hK => Pi.single_eq_of_ne (fun e => hJ ?_) _
    exact (mem_columnSets_iff eB hAI hA hI).2 ⟨K, (Finset.mem_filter.1 hK).2, e⟩
  · rw [columnCoord_apply, Finset.sum_apply, Finset.sum_eq_single K, Pi.single_eq_same, hv K]
    · intro K' _ hne
      refine Pi.single_eq_of_ne (fun e => hne ?_) _
      have e' := congrArg (fun J => J ∩ univ.map eB.toEmbedding) e
      have hK₀ : ∀ L : Finset β, columnSet A eB L ∩ univ.map eB.toEmbedding =
          L.map eB.toEmbedding := fun L => by
        rw [columnSet, Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 fun a ha hab => ?_),
          Finset.empty_union, Finset.inter_eq_left.2 (Finset.map_subset_map.2 L.subset_univ)]
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hab
        exact disjoint_base eB hI b (hAI ha)
      simp only [hK₀] at e'
      exact (Finset.map_injective _ e').symm
    · exact fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ K, hK⟩) hn

/-- The families of a cochain vanish outside finitely many labels. -/
theorem IsCoordinates.exists_columnCoord_eq_zero (x : M.Cochain) :
    ∃ S : Finset κ, ∀ c ∉ S, h.columnCoord eB φ hd x c = 0 := by
  classical
  choose S hS using fun K => h.exists_coord_eq_zero eB φ hd K (x (columnSet A eB K))
  exact ⟨Finset.univ.biUnion S, fun c hc => funext fun K => hS K c fun hK =>
    hc (Finset.mem_biUnion.2 ⟨K, Finset.mem_univ K, hK⟩)⟩

include hAI hA hI in
/-- **The leading differential of a column in coordinates.** -/
theorem IsCoordinates.columnCoord_leadingOn (L : M.LevelSplit) {d : Module.End R V}
    (hd₀ : ∀ m c, p (L.d₀ m) c = d (p m c)) (x : M.Cochain) (c : κ) {K : Finset β}
    (hK : K.Nonempty) :
    h.columnCoord eB φ hd
        (L.leadingOn (univ.map eB.toEmbedding) (columnSets I (univ.map eB.toEmbedding) A) x) c K =
      (-1 : R) ^ A.card •
        LocalizedCech.differential (fun b => ψ (X (eB b))) φ d (h.columnCoord eB φ hd x c) K := by
  have hJ := (mem_columnSets_iff eB hAI hA hI).2 ⟨K, hK, rfl⟩
  have hdisj : Disjoint A (K.map eB.toEmbedding) := Finset.disjoint_left.2 fun a ha hab => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hab
    exact disjoint_base eB hI b (hAI ha)
  have hinter : columnSet A eB K ∩ univ.map eB.toEmbedding = K.map eB.toEmbedding := by
    rw [columnSet, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 fun a ha hab => ?_),
      Finset.empty_union, Finset.inter_eq_left.2 (Finset.map_subset_map.2 K.subset_univ)]
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hab
    exact disjoint_base eB hI b (hAI ha)
  rw [columnCoord_apply, L.leadingOn_apply_of_mem _ _ hJ, hinter, Finset.sum_map,
    LocalizedCech.differential_apply, map_add, map_sum, Pi.add_apply, Finset.sum_apply, smul_add,
    Finset.smul_sum]
  congr 1
  · rw [h.coord_smul, Pi.smul_apply, h.coord_localEnd eB φ hd hd₀, columnCoord_apply, smul_smul,
      Finset.card_union_of_disjoint hdisj, Finset.card_map, map_pow, map_neg, map_one, pow_add]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hset : (columnSet A eB K).erase (eB b) = columnSet A eB (K.erase b) := by
      rw [columnSet, columnSet, Finset.erase_union_distrib, Finset.map_erase,
        Finset.erase_eq_of_notMem fun ha => disjoint_base eB hI b (hAI ha)]
      rfl
    have hr : h.coord eB φ hd K (restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal
          ((columnSet A eB K).erase (eB b)) (columnSet A eB K)
            (x ((columnSet A eB K).erase (eB b)))) c =
        restrict (fun b => ψ (X (eB b))) φ (K.erase b) K
          (h.columnCoord eB φ hd x c (K.erase b)) := by
      rw [hset]
      exact h.coord_restrict eB φ hd (K.erase_subset b) _ c
    rw [h.coord_smul, Pi.smul_apply, RelEmbedding.coe_toEmbedding, hr, smul_smul]
    congr 1
    rw [LocalizedCech.sign, LocalizedCech.sign, map_pow, map_neg, map_one, ← pow_add,
      columnSet, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_eq_self.2 fun a ha => hI a (hAI ha) b, Finset.filter_map, Finset.card_map]
    congr 3
    ext a
    simp

end LocalizedCech.WeightedModule

end
