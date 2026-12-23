import Canon.MatrixFactorization.Equivariant.Weight

/-!
# Merging the forms of two copies of the unipotent radical

Along the diagonal embedding of one copy of `B` into two, the two generators of a position go to
the generator of that position.  This file has the map of forms, the merged field, and their
compatibility with the total operators, under an equivariant map of spaces with the corresponding
map of groups.
-/

noncomputable section

namespace MatrixFactorization

namespace Forms

theorem shuffle_image {I J : Type*} [LinearOrder I] [LinearOrder J] {f : I → J}
    (hf : StrictMono f) (A B : Finset I) : shuffle (A.image f) (B.image f) = shuffle A B := by
  unfold shuffle
  congr 1
  refine (Finset.card_nbij (fun p => (f p.1, f p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨Finset.mem_image_of_mem f hp.1.1, Finset.mem_image_of_mem f hp.1.2⟩,
      hf.lt_iff_lt.2 hp.2⟩
  · intro p _ q _ h
    exact Prod.ext (hf.injective (congrArg Prod.fst h)) (hf.injective (congrArg Prod.snd h))
  · rintro ⟨x, y⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_image, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, h⟩ := hp
    exact ⟨(u, v), by simp [hu, hv, hf.lt_iff_lt.1 h], rfl⟩

theorem shuffle_of_forall_lt {I : Type*} [LinearOrder I] {A B : Finset I}
    (h : ∀ x ∈ A, ∀ y ∈ B, x < y) : shuffle A B = 1 := by
  rw [shuffle, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_), pow_zero]
  intro p hp
  exact not_lt.2 (h _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2).le

end Forms

variable {n : ℕ}

theorem Root.moveTo_strictMono (k : Fin 2) :
    StrictMono fun a : Root n 1 => a.moveTo k := by
  intro a b h
  have ha : a.copy = 0 := Subsingleton.elim _ _
  have hb : b.copy = 0 := Subsingleton.elim _ _
  change toLex (a.copy, toLex (a.row, a.col)) < toLex (b.copy, toLex (b.row, b.col)) at h
  rw [ha, hb, Prod.Lex.toLex_lt_toLex] at h
  change toLex (k, toLex (a.row, a.col)) < toLex (k, toLex (b.row, b.col))
  rw [Prod.Lex.toLex_lt_toLex]
  exact h.imp (fun h => absurd h (lt_irrefl _)) fun h => ⟨rfl, h.2⟩

theorem Root.moveTo_zero_lt_moveTo_one (a b : Root n 1) :
    (a.moveTo 0 : Root n 2) < b.moveTo 1 := by
  change toLex ((0 : Fin 2), toLex (a.row, a.col)) < toLex ((1 : Fin 2), toLex (b.row, b.col))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl (show (0 : Fin 2) < 1 by decide)

theorem Root.moveTo_copy (b : Root n 2) : (b.moveTo (0 : Fin 1)).moveTo b.copy = b :=
  rfl

/-- The roots of two copies over a set `T` of positions, `A` of them in the first copy. -/
def splitRoots (A T : Finset (Root n 1)) : Finset (Root n 2) :=
  A.image (fun a => a.moveTo 0) ∪ (T \ A).image (fun a => a.moveTo 1)

theorem moveTo_mem_image_iff (b : Root n 2) (k : Fin 2) (A : Finset (Root n 1)) :
    b ∈ A.image (fun a => a.moveTo k) ↔ b.copy = k ∧ b.moveTo 0 ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    refine ⟨rfl, ?_⟩
    convert ha using 1
    exact Root.ext' (Subsingleton.elim _ _) rfl rfl
  · rintro ⟨rfl, h⟩
    exact Finset.mem_image.2 ⟨_, h, rfl⟩

theorem mem_splitRoots {b : Root n 2} {A T : Finset (Root n 1)} :
    b ∈ splitRoots A T ↔
      (b.copy = 0 ∧ b.moveTo 0 ∈ A) ∨ (b.copy = 1 ∧ b.moveTo 0 ∈ T \ A) := by
  rw [splitRoots, Finset.mem_union, moveTo_mem_image_iff, moveTo_mem_image_iff]

theorem disjoint_images (A B : Finset (Root n 1)) :
    Disjoint (A.image fun a => (a.moveTo 0 : Root n 2))
      (B.image fun a => (a.moveTo 1 : Root n 2)) := by
  rw [Finset.disjoint_left]
  intro b h h'
  rw [moveTo_mem_image_iff] at h h'
  exact absurd (h.1.symm.trans h'.1) (by decide)

theorem card_splitRoots {A T : Finset (Root n 1)} (h : A ⊆ T) :
    (splitRoots A T).card = T.card := by
  rw [splitRoots, Finset.card_union_of_disjoint (disjoint_images _ _),
    Finset.card_image_of_injective _ (Root.moveTo_strictMono 0).injective,
    Finset.card_image_of_injective _ (Root.moveTo_strictMono 1).injective,
    add_comm, Finset.card_sdiff_add_card_eq_card h]

section Merge

variable {Z Z' : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- Forms of two copies as forms of one copy: the generators of both copies at a position go to
the generator of that position, and the values are composed with a map of points. -/
def mergeForms (π : Z' → Z) : (Finset (Root n 2) → Z → V) →ₗ[ℂ] Finset (Root n 1) → Z' → V where
  toFun M T z := ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • M (splitRoots A T) (π z)
  map_add' M M' := by funext T z; simp [Finset.sum_add_distrib]
  map_smul' c M := by funext T z; simp [Finset.smul_sum, smul_comm c]

variable (π : Z' → Z)

theorem mergeForms_single_empty (f : Z → V) :
    mergeForms (n := n) π (Forms.single ∅ f) = Forms.single ∅ fun z => f (π z) := by
  funext T z
  show ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • Forms.single ∅ f (splitRoots A T) (π z) = _
  by_cases hT : T = ∅
  · subst hT
    simp [splitRoots, Forms.single_apply_self]
  · rw [Forms.single_apply_ne hT]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [Forms.single_apply_ne]
    · simp
    · intro h
      have := card_splitRoots (Finset.mem_powerset.1 hA)
      rw [h, Finset.card_empty] at this
      exact hT (Finset.card_eq_zero.1 this.symm)

theorem mergeForms_ext (b : Root n 2) (M : Finset (Root n 2) → Z → V) :
    mergeForms π (Forms.ext b M) = Forms.ext (b.moveTo 0) (mergeForms π M) := by
  funext T z
  show ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • Forms.ext b M (splitRoots A T) (π z) = _
  set r : Root n 1 := b.moveTo 0 with hr
  rw [Forms.ext_apply]
  by_cases hrT : r ∈ T
  swap
  · rw [if_neg hrT]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [Forms.ext_apply, if_neg, smul_zero]
    rw [mem_splitRoots, not_or, not_and, not_and]
    exact ⟨fun _ h => hrT (Finset.mem_powerset.1 hA h),
      fun _ h => hrT (Finset.mem_sdiff.1 h).1⟩
  rw [if_pos hrT]
  show _ = Forms.shuffle {r} (T.erase r) •
    ∑ A ∈ (T.erase r).powerset, Forms.shuffle A (T.erase r \ A) • M (splitRoots A (T.erase r)) (π z)
  rw [Finset.smul_sum]
  have hb : b = r.moveTo b.copy := rfl
  have h0 : ∀ A' : Finset (Root n 1), A' ⊆ T.erase r → b.copy = 0 →
      Forms.shuffle (insert r A') (T \ insert r A') •
          Forms.ext b M (splitRoots (insert r A') T) (π z) =
        Forms.shuffle {r} (T.erase r) •
          Forms.shuffle A' (T.erase r \ A') • M (splitRoots A' (T.erase r)) (π z) := by
    intro A' hA' hc
    have hrA : r ∉ A' := fun h => Finset.notMem_erase r T (hA' h)
    have e1 : T \ insert r A' = T.erase r \ A' := by ext x; simp; tauto
    have e2 : (splitRoots (insert r A') T).erase b = splitRoots A' (T.erase r) := by
      ext x
      simp only [Finset.mem_erase, mem_splitRoots, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨hne, ⟨hx, h | h⟩ | ⟨hx, hT', h⟩⟩
        · exact absurd (Root.ext' (hx.trans hc.symm) (congrArg (fun a : Root n 1 => a.row) h)
            (congrArg (fun a : Root n 1 => a.col) h)) hne
        · exact Or.inl ⟨hx, h⟩
        · push Not at h
          exact Or.inr ⟨hx, ⟨h.1, hT'⟩, h.2⟩
      · rintro (⟨hx, h⟩ | ⟨hx, ⟨hne, hT'⟩, h⟩)
        · exact ⟨fun e => hrA (by rw [hr, ← e]; exact h), Or.inl ⟨hx, Or.inr h⟩⟩
        · exact ⟨fun e => hne (by rw [hr, e]), Or.inr ⟨hx, hT', by push Not; exact ⟨hne, h⟩⟩⟩
    rw [Forms.ext_apply, if_pos (mem_splitRoots.2 (Or.inl ⟨hc, Finset.mem_insert_self _ _⟩)),
      e2, e1, smul_smul, smul_smul]
    congr 1
    rw [Finset.insert_eq, Forms.shuffle_union_left (Finset.disjoint_singleton_left.2 hrA),
      splitRoots, Forms.shuffle_union_right _ (disjoint_images _ _)]
    have hb0 : ({b} : Finset (Root n 2)) =
        ({r} : Finset (Root n 1)).image fun a => a.moveTo 0 := by
      rw [Finset.image_singleton, hb, hc]
    rw [hb0, Forms.shuffle_image (Root.moveTo_strictMono 0),
      Forms.shuffle_of_forall_lt (B := (T.erase r \ A').image _) (fun x hx y hy => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
        exact Root.moveTo_zero_lt_moveTo_one u v)]
    conv_rhs => rw [show T.erase r = A' ∪ (T.erase r \ A') from
      (Finset.union_sdiff_of_subset hA').symm,
      Forms.shuffle_union_right _ Finset.disjoint_sdiff]
    rw [Finset.union_sdiff_of_subset hA']
    ring
  have h1 : ∀ A' : Finset (Root n 1), A' ⊆ T.erase r → b.copy = 1 →
      Forms.shuffle A' (T \ A') • Forms.ext b M (splitRoots A' T) (π z) =
        Forms.shuffle {r} (T.erase r) •
          Forms.shuffle A' (T.erase r \ A') • M (splitRoots A' (T.erase r)) (π z) := by
    intro A' hA' hc
    have hrA : r ∉ A' := fun h => Finset.notMem_erase r T (hA' h)
    have e1 : T \ A' = insert r (T.erase r \ A') := by
      ext x
      by_cases hx : x = r
      · subst hx; simp [hrT, hrA]
      · simp [hx]
    have e2 : (splitRoots A' T).erase b = splitRoots A' (T.erase r) := by
      ext x
      simp only [Finset.mem_erase, mem_splitRoots, Finset.mem_sdiff]
      constructor
      · rintro ⟨hne, ⟨hx, h⟩ | ⟨hx, hT', h⟩⟩
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, ⟨fun e => hne (Root.ext' (hx.trans hc.symm)
            (congrArg (fun a : Root n 1 => a.row) e) (congrArg (fun a : Root n 1 => a.col) e)),
            hT'⟩, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, ⟨hne, hT'⟩, h⟩)
        · exact ⟨fun e => hrA (by rw [hr, ← e]; exact h), Or.inl ⟨hx, h⟩⟩
        · exact ⟨fun e => hne (by rw [hr, e]), Or.inr ⟨hx, hT', h⟩⟩
    rw [Forms.ext_apply,
      if_pos (mem_splitRoots.2 (Or.inr ⟨hc, Finset.mem_sdiff.2 ⟨hrT, hrA⟩⟩)), e2, e1,
      smul_smul, smul_smul]
    congr 1
    have hd : Disjoint {r} (T.erase r \ A') := Finset.disjoint_singleton_left.2
      fun h => Finset.notMem_erase r T (Finset.mem_sdiff.1 h).1
    rw [Finset.insert_eq, Forms.shuffle_union_right _ hd, splitRoots,
      Forms.shuffle_union_right _ (disjoint_images _ _)]
    have hb1 : ({b} : Finset (Root n 2)) =
        ({r} : Finset (Root n 1)).image fun a => a.moveTo 1 := by
      rw [Finset.image_singleton, hb, hc]
    have hcomm : Forms.shuffle ({b} : Finset (Root n 2)) (A'.image fun a => a.moveTo 0) =
        (-1 : ℂ) ^ A'.card := by
      rw [Forms.shuffle_comm (Finset.disjoint_singleton_right.2 fun h => by
          rw [moveTo_mem_image_iff, hc] at h
          exact absurd h.1 (by decide)),
        Finset.card_singleton, mul_one,
        Finset.card_image_of_injective _ (Root.moveTo_strictMono 0).injective,
        Forms.shuffle_of_forall_lt, mul_one]
      intro x hx y hy
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_singleton.1 hy, hb, hc]
      exact Root.moveTo_zero_lt_moveTo_one u r
    rw [hcomm, hb1, Forms.shuffle_image (Root.moveTo_strictMono 1),
      Forms.shuffle_comm (Finset.disjoint_singleton_left.2 hrA : Disjoint {r} A'),
      Finset.card_singleton, one_mul]
    conv_rhs => rw [show T.erase r = A' ∪ (T.erase r \ A') from
      (Finset.union_sdiff_of_subset hA').symm,
      Forms.shuffle_union_right _ Finset.disjoint_sdiff]
    rw [Finset.union_sdiff_of_subset hA']
    have hsq : (-1 : ℂ) ^ A'.card * (-1) ^ A'.card = 1 := by rw [← mul_pow]; simp
    linear_combination (Forms.shuffle {r} A' * Forms.shuffle A' (T.erase r \ A') *
      Forms.shuffle {r} (T.erase r \ A')) * hsq
  have hins : insert r (T.erase r) = T := Finset.insert_erase hrT
  conv_lhs => rw [← hins, Finset.sum_powerset_insert (Finset.notMem_erase r T), hins]
  have zero_of : ∀ A : Finset (Root n 1), b ∉ splitRoots A T →
      Forms.shuffle A (T \ A) • Forms.ext b M (splitRoots A T) (π z) = 0 := fun A h => by
    rw [Forms.ext_apply, if_neg h, smul_zero]
  by_cases hc : b.copy = 0
  · rw [Finset.sum_eq_zero (s := (T.erase r).powerset) (fun A hA => zero_of A ?_), zero_add]
    · exact Finset.sum_congr rfl fun A hA => h0 A (Finset.mem_powerset.1 hA) hc
    · rw [mem_splitRoots, not_or]
      exact ⟨fun h => Finset.notMem_erase r T (Finset.mem_powerset.1 hA h.2),
        fun h => absurd (hc.symm.trans h.1) (by decide)⟩
  · have hc1 : b.copy = 1 := by omega
    rw [Finset.sum_eq_zero (s := (T.erase r).powerset) (f := fun A =>
      Forms.shuffle (insert r A) (T \ insert r A) •
        Forms.ext b M (splitRoots (insert r A) T) (π z)) (fun A hA => zero_of _ ?_), add_zero]
    · exact Finset.sum_congr rfl fun A hA => h1 A (Finset.mem_powerset.1 hA) hc1
    · rw [mem_splitRoots, not_or]
      exact ⟨fun h => hc h.1, fun h => (Finset.mem_sdiff.1 h.2).2 (Finset.mem_insert_self _ _)⟩

/-- Merging is multiplicative. -/
theorem mergeForms_mul (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)
    (x : Finset (Root n 2) → Z → V) (y : Finset (Root n 2) → Z → V') :
    mergeForms π (Forms.mul B σ x y) =
      Forms.mul B σ (mergeForms π x) (mergeForms π y) := by
  refine Forms.eq_of_single (fun x => mergeForms π (Forms.mul B σ x y))
    (fun x => Forms.mul B σ (mergeForms π x) (mergeForms π y))
    (fun _ _ => by rw [Forms.add_mul, map_add]) (fun _ _ => by rw [map_add, Forms.add_mul])
    (fun A f => ?_) x
  induction A using Finset.induction generalizing f with
  | empty =>
    rw [mergeForms_single_empty, Forms.single_empty_mul, Forms.single_empty_mul]
    funext T z
    show ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) •
      B ((σ ^ (splitRoots A T).card) (f (π z))) (y (splitRoots A T) (π z)) =
        B ((σ ^ T.card) (f (π z)))
          (∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • y (splitRoots A T) (π z))
    rw [map_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [card_splitRoots (Finset.mem_powerset.1 hA), map_smul]
  | insert a s ha ih =>
    have e : Forms.single (insert a s) f =
        Forms.ext a (Forms.single s (Forms.shuffle {a} s • f)) := by
      rw [Forms.ext_single, if_neg ha, smul_smul, Forms.shuffle_mul_self, one_smul,
        ← Finset.insert_eq]
    rw [e, ← Forms.ext_mul, mergeForms_ext, ih, mergeForms_ext, Forms.ext_mul]

end Merge

/-! ### Pullback along the diagonal -/

namespace BorelSpace

variable {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n 2} {S' : BorelSpace G' R₀' n 1}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n 2) W}
  {ρ' : Representation ℂ (EquivGroup G' n 1) W}

/-- An element of `G` in the group of a space. -/
abbrev groupIncl (g : G) : EquivGroup G n 2 :=
  (g, 1, 1)

/-- A map fixed by `G`, restricted along a map equivariant for the diagonal, is differentiated by
the sum of the two copies of a root. -/
theorem lie_comp_diagonal (hρ : IsRationalRep R₀ ρ) {π : S'.Point → S.Point}
    {φ : EquivGroup G' n 1 →* EquivGroup G n 2} {γ : Root n 1 → ℂ → G}
    (hπ : ∀ h z, π (h • z) = φ h • π z)
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = ρ (φ (rootSubgroup a t)) w)
    (hφ : ∀ a t, φ (rootSubgroup a t) =
      groupIncl (γ a t) * (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t))
    (a : Root n 1) {f : S.Point → W} (hf : f ∈ regularMaps S.ring W)
    (hfix : ∀ g, S.mapRep ρ (groupIncl g) f = f) :
    S'.lie ρ' a (fun z => f (π z)) =
      fun z => (S.lie ρ (a.moveTo 0) f + S.lie ρ (a.moveTo 1) f) (π z) := by
  set F : regularMaps S.ring W := ⟨f, hf⟩
  let L := (LinearMap.funLeft ℂ W π).comp (regularMaps S.ring W).subtype
  let y : ℂ → regularMaps S.ring W := S.curve ρ (a.moveTo 1) F
  have hy := curve_mem_regularMaps (S := S) hρ (a.moveTo 1) F
  have hswap : ∀ t, groupIncl (γ a t) *
      (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t) =
      rootSubgroup (G := G) (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t * groupIncl (γ a t) :=
    fun t => Prod.ext (by simp [rootSubgroup]) (Prod.ext (by simp) (by simp))
  have e : (fun t => S'.mapRep ρ' (rootSubgroup a t) fun z => f (π z)) =
      fun t => LinearMap.funLeft ℂ W π
        (S.mapRep ρ (rootSubgroup (a.moveTo 0) t) (y t).1) := by
    funext t z
    rw [mapRep_apply, hπ, map_inv, hρρ']
    show S.mapRep ρ (φ (rootSubgroup a t)) f (π z) = _
    rw [hφ, hswap, map_mul, Module.End.mul_apply, hfix, map_mul, Module.End.mul_apply]
    rfl
  have hc : (fun t => S.mapRep ρ (rootSubgroup (a.moveTo 0) t) (y t).1) ∈
      regularMaps polyRing (S.Point → W) := by
    refine regularMaps_induction (P := fun y : ℂ → regularMaps S.ring W =>
      (fun t => S.mapRep ρ (rootSubgroup (a.moveTo 0) t) (y t).1) ∈
        regularMaps polyRing (S.Point → W)) hy (fun b hb v => ?_) (fun u v hu hv => ?_)
    · have := bilinear_mem_regularMaps (LinearMap.lsmul ℂ (S.Point → W))
        (regularMaps_complex.2 hb) (curve_mem hρ (a.moveTo 0) v.2)
      simpa using this
    · simp only [Pi.add_apply, Submodule.coe_add, map_add]
      exact add_mem hu hv
  rw [lie, e, curveDeriv_linearMap (LinearMap.funLeft ℂ W π) hc, curveDeriv_mapRep hρ _ hy]
  funext z
  show (S.lie ρ (a.moveTo 0) (S.mapRep ρ (rootSubgroup (a.moveTo 1) 0) f) +
    (curveDeriv (S.curve ρ (a.moveTo 1) F)).1) (π z) = _
  rw [coe_curveDeriv_curve hρ, rootSubgroup_zero, map_one, Module.End.one_apply]

theorem mergeForms_mem_cochains {π : S'.Point → S.Point}
    (hπ : ∀ a ∈ S.ring, (fun z => a (π z)) ∈ S'.ring)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    mergeForms π M ∈ S'.cochains W := fun T => by
  have : mergeForms π M T = ∑ A ∈ T.powerset,
      Forms.shuffle A (T \ A) • fun z => M (splitRoots A T) (π z) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (comp_mem_regularMaps π hπ (hM _))

variable {π : S'.Point → S.Point} {φ : EquivGroup G' n 1 →* EquivGroup G n 2}
  {γ : Root n 1 → ℂ → G}

/-- The differential of a merged cochain fixed by `G` is the merged differential. -/
theorem ce_mergeForms (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀' ρ')
    (hπ : ∀ h z, π (h • z) = φ h • π z) (hring : ∀ a ∈ S.ring, (fun z => a (π z)) ∈ S'.ring)
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = ρ (φ (rootSubgroup a t)) w)
    (hφ : ∀ a t, φ (rootSubgroup a t) =
      groupIncl (γ a t) * (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t))
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W)
    (hfix : ∀ T g, S.mapRep ρ (groupIncl g) (M T) = M T) :
    S'.ce ρ' (mergeForms π M) = mergeForms π (S.ce ρ M) := by
  have hsum : ∀ {α : Type} (s : Finset α) (x : α → Finset (Root n 2) → S.Point → W),
      (∀ i ∈ s, x i ∈ S.cochains W) →
      (∀ i ∈ s, S'.ce ρ' (mergeForms π (x i)) = mergeForms π (S.ce ρ (x i))) →
      S'.ce ρ' (mergeForms π (∑ i ∈ s, x i)) = mergeForms π (S.ce ρ (∑ i ∈ s, x i)) := by
    intro α s x hx he
    classical
    induction s using Finset.induction with
    | empty => simp [ce, ceOn_zero hρ, ceOn_zero hρ']
    | insert i s hi ih =>
      have hi' := hx i (Finset.mem_insert_self i s)
      have hs : ∑ j ∈ s, x j ∈ S.cochains W :=
        Submodule.sum_mem _ fun j hj => hx j (Finset.mem_insert_of_mem hj)
      have hr := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        fun j hj => he j (Finset.mem_insert_of_mem hj)
      have hq := he i (Finset.mem_insert_self i s)
      simp only [ce] at hr hq ⊢
      rw [Finset.sum_insert hi, map_add, ceOn_add hρ' (mergeForms_mem_cochains hring hi')
        (mergeForms_mem_cochains hring hs), ceOn_add hρ hi' hs, map_add, hq, hr]
  rw [← Forms.sum_single M]
  refine hsum _ _ (fun A _ => single_mem_cochains _ (hM A)) fun A _ => ?_
  suffices h : ∀ (A : Finset (Root n 2)) (f : S.Point → W), f ∈ regularMaps S.ring W →
      (∀ g, S.mapRep ρ (groupIncl g) f = f) →
      S'.ce ρ' (mergeForms π (Forms.single A f)) = mergeForms π (S.ce ρ (Forms.single A f)) from
    h A _ (hM A) (hfix A)
  intro A
  induction A using Finset.induction with
  | empty =>
    intro f hf hfix
    simp only [ce]
    rw [mergeForms_single_empty, ceOn_single_empty, ceOn_single_empty,
      Finset.filter_true_of_mem fun (a : Root n 1) _ => Finset.mem_univ a.copy,
      Finset.filter_true_of_mem fun (a : Root n 2) _ => Finset.mem_univ a.copy, map_sum]
    simp only [mergeForms_ext, mergeForms_single_empty]
    have hb : ∀ a : Root n 1, Forms.ext a (Forms.single ∅ (S'.lie ρ' a fun z => f (π z))) =
        Forms.ext a (Forms.single ∅ fun z => S.lie ρ (a.moveTo 0) f (π z)) +
          Forms.ext a (Forms.single ∅ fun z => S.lie ρ (a.moveTo 1) f (π z)) := fun a => by
      rw [lie_comp_diagonal hρ hπ hρρ' hφ a hf hfix, ← Forms.ext_add]
      congr 1
      funext T
      by_cases hT : T = ∅
      · subst hT; funext z; simp [Forms.single_apply_self]
      · funext z; simp [Forms.single_apply_ne hT]
    rw [Finset.sum_congr rfl fun a _ => hb a, Finset.sum_add_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Root n 2))
      fun b => b.copy = 0]
    congr 1
    · refine Finset.sum_bij' (fun a _ => a.moveTo 0) (fun b _ => b.moveTo 0) ?_ ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro b _; simp
      · intro a _; exact Root.ext' (Subsingleton.elim _ _) rfl rfl
      · intro b hb'; exact Root.ext' (Finset.mem_filter.1 hb').2.symm rfl rfl
      · intro a _
        rw [show (a.moveTo (0 : Fin 2)).moveTo (0 : Fin 1) = a from
          Root.ext' (Subsingleton.elim _ _) rfl rfl]
    · refine Finset.sum_bij' (fun a _ => a.moveTo 1) (fun b _ => b.moveTo 0) ?_ ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro b _; simp
      · intro a _; exact Root.ext' (Subsingleton.elim _ _) rfl rfl
      · intro b hb'
        have := (Finset.mem_filter.1 hb').2
        exact Root.ext' (show (1 : Fin 2) = b.copy by omega) rfl rfl
      · intro a _
        rw [show (a.moveTo (1 : Fin 2)).moveTo (0 : Fin 1) = a from
          Root.ext' (Subsingleton.elim _ _) rfl rfl]
  | insert a s ha ih =>
    intro f hf hfix
    have he : Forms.single (insert a s) f =
        Forms.ext a (Forms.single s (Forms.shuffle {a} s • f)) := by
      rw [Forms.ext_single, if_neg ha, smul_smul, Forms.shuffle_mul_self, one_smul,
        ← Finset.insert_eq]
    have hg : Forms.single s (Forms.shuffle {a} s • f) ∈ S.cochains W :=
      single_mem_cochains _ (Submodule.smul_mem _ _ hf)
    have hi := ih (Forms.shuffle {a} s • f) (Submodule.smul_mem _ _ hf) fun g => by
      rw [map_smul, hfix]
    simp only [ce] at hi ⊢
    rw [he, mergeForms_ext, ceOn_ext hρ a hg, ceOn_ext hρ' _ (mergeForms_mem_cochains hring hg),
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), hi, map_sub, map_neg, map_sum,
      mergeForms_ext]
    simp only [mergeForms_ext]

/-- The field of operators merged along the diagonal. -/
def mergeField {V : Type*} [AddCommGroup V] [Module ℂ V] (π : S'.Point → S.Point)
    (d : S.Field W V) : S'.Field W V :=
  mergeForms π d

theorem act_mergeForms {σ σ' : W →ₗ[ℂ] W} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ τ' : V →ₗ[ℂ] V} (hσ : conjParity σ' τ' = conjParity σ τ)
    (d : S.Field W V) (M : Finset (Root n 2) → S.Point → W) :
    S'.act σ' τ' (mergeField π d) (mergeForms π M) = mergeForms π (S.act σ τ d M) := by
  rw [act, act, mergeField, mergeForms_mul, hσ]

/-- `G` acts trivially on the generators. -/
theorem formRep_groupIncl (ρ : Representation ℂ (EquivGroup G n 2) W) (g : G)
    (T : Finset (Root n 2)) (M : Finset (Root n 2) → S.Point → W) :
    S.formRep ρ (g, 1, 1) M T = S.mapRep ρ (groupIncl g) (M T) := by
  have h1 : monomialWeight G T ((g, 1, 1) : StrongGroup G n 2) = 1 := by
    simp [monomialWeight, rootWeight]
  have h2 : strongIncl G n 2 ((g, 1, 1) : StrongGroup G n 2) = groupIncl g :=
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  simp only [formRep, h1, h2, Units.val_one, one_smul]

end BorelSpace

open BorelSpace in
/-- The merged total operator commutes with merging, on cochains fixed by `G`. -/
theorem EquivariantFactorization.totalOp_mergeForms {G G' : Type} [Group G] [Group G']
    {R₀ : Subalgebra ℂ (G → ℂ)} {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n 2}
    {S' : BorelSpace G' R₀' n 1} {F : S.Point → ℂ} (X : MixedFactorization S F)
    {ρ' : Representation ℂ (EquivGroup G' n 1) X.carrier} {σ' : X.carrier →ₗ[ℂ] X.carrier}
    {π : S'.Point → S.Point} {φ : EquivGroup G' n 1 →* EquivGroup G n 2} {γ : Root n 1 → ℂ → G}
    (hρ' : IsRationalRep R₀' ρ') (hπ : ∀ h z, π (h • z) = φ h • π z)
    (hring : ∀ a ∈ S.ring, (fun z => a (π z)) ∈ S'.ring)
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = X.rep (φ (rootSubgroup a t)) w)
    (hφ : ∀ a t, φ (rootSubgroup a t) =
      groupIncl (γ a t) * (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t))
    (hσ : conjParity σ' σ' = conjParity X.sign X.sign)
    {M : Finset (Root n 2) → S.Point → X.carrier} (hM : M ∈ S.cochains X.carrier)
    (hfix : ∀ g, S.formRep X.rep (g, 1, 1) M = M) :
    S'.totalOp ρ' σ' (mergeField π X.diff) (mergeForms π M) = mergeForms π (X.total M) := by
  have hfix' : ∀ T g, S.mapRep X.rep (groupIncl g) (M T) = M T := fun T g => by
    rw [← formRep_groupIncl, hfix]
  rw [totalOp, ce_mergeForms X.rational hρ' hπ hring hρρ' hφ hM hfix', act_mergeForms hσ,
    ← map_add]
  rfl

open BorelSpace in
/-- The merged total operator squares to zero where the potential vanishes, when every constant
extends to a map fixed by `G`. -/
theorem EquivariantFactorization.totalOp_merge_totalOp_merge {G G' : Type} [Group G] [Group G']
    {R₀ : Subalgebra ℂ (G → ℂ)} {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n 2}
    {S' : BorelSpace G' R₀' n 1} {F : S.Point → ℂ} (X : MixedFactorization S F)
    {ρ' : Representation ℂ (EquivGroup G' n 1) X.carrier} {σ' : X.carrier →ₗ[ℂ] X.carrier}
    {π : S'.Point → S.Point} {φ : EquivGroup G' n 1 →* EquivGroup G n 2} {γ : Root n 1 → ℂ → G}
    (hρ' : IsRationalRep R₀' ρ') (hπ : ∀ h z, π (h • z) = φ h • π z)
    (hring : ∀ a ∈ S.ring, (fun z => a (π z)) ∈ S'.ring) (hF : ∀ z, F (π z) = 0)
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = X.rep (φ (rootSubgroup a t)) w)
    (hφ : ∀ a t, φ (rootSubgroup a t) =
      groupIncl (γ a t) * (rootSubgroup (a.moveTo 0) t * rootSubgroup (a.moveTo 1) t))
    (hσ : conjParity σ' σ' = conjParity X.sign X.sign) (hσσ : ∀ w, σ' (σ' w) = w)
    (hd : S'.IsHomogeneous ρ' σ' ρ' σ' 1 (mergeField π X.diff))
    (hlift : ∀ w, ∃ f ∈ regularMaps S.ring X.carrier,
      (∀ g, S.mapRep X.rep (groupIncl g) f = f) ∧ ∀ z, f (π z) = w)
    {m : Finset (Root n 1) → S'.Point → X.carrier} (hm : m ∈ S'.cochains X.carrier) :
    S'.totalOp ρ' σ' (mergeField π X.diff) (S'.totalOp ρ' σ' (mergeField π X.diff) m) = 0 := by
  refine (total_total_of_const (F := fun _ => 0) hρ' hσσ hd.regular hd.parity (fun w => ?_) m hm).trans
    (funext fun T => funext fun z => by simp [potentialMul])
  obtain ⟨f, hf, hfix, hw⟩ := hlift w
  have key : ∀ M ∈ S.cochains X.carrier, (∀ g, S.formRep X.rep (g, 1, 1) M = M) →
      S'.totalOp ρ' σ' (mergeField π X.diff) (mergeForms π M) = mergeForms π (X.total M) :=
    fun M hM hfix => X.totalOp_mergeForms hρ' hπ hring hρρ' hφ hσ hM hfix
  set M := Forms.single (∅ : Finset (Root n 2)) f with hMdef
  have hM : M ∈ S.cochains X.carrier := single_mem_cochains _ hf
  have hMfix : ∀ g, S.formRep X.rep (g, 1, 1) M = M := fun g => funext fun T => by
    rw [formRep_groupIncl]
    by_cases hT : T = ∅
    · subst hT; rw [hMdef, Forms.single_apply_self, hfix]
    · rw [hMdef, Forms.single_apply_ne hT, map_zero]
  have hTfix : ∀ g, S.formRep X.rep (g, 1, 1) (X.total M) = X.total M := fun g => by
    have h : X.total (S.formRep X.rep (g, 1, 1) M) = S.formRep X.rep (g, 1, 1) (X.total M) := by
      simp only [EquivariantFactorization.total, totalOp, ce, formRep_add,
        ceOn_formRep _ X.rational _ hM, act_formRep _ X.sign_sign X.homogeneous]
      simp
    rw [hMfix] at h
    exact h.symm
  rw [show (Forms.single ∅ fun _ : S'.Point => w) = mergeForms π M by
      rw [hMdef, mergeForms_single_empty]; simp only [hw],
    key M hM hMfix, key _ (X.total_mem_cochains hM) hTfix,
    show X.total (X.total M) = S.potentialMul F M from X.total_total M hM]
  funext T z
  show ∑ A ∈ T.powerset, Forms.shuffle A (T \ A) • (F (π z) • M (splitRoots A T) (π z)) =
    (0 : ℂ) • mergeForms π M T z
  simp [hF]

end MatrixFactorization
