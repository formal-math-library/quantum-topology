import Canon.MatrixFactorization.Equivariant.Commutator

/-!
# The square of the Chevalley–Eilenberg differential

The differential of the cochains of the unipotent radicals squares to zero: it squares to zero on
values by the commutation relations and on generators by the Jacobi identity, and it is a
derivation.
-/

noncomputable section

namespace MatrixFactorization

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem ext_sum {α : Type*} (a : I) (s : Finset α) (m : α → Finset I → Z → V) :
    ext a (∑ i ∈ s, m i) = ∑ i ∈ s, ext a (m i) :=
  mul_sum _ _ s _ m

theorem int_sum {α : Type*} (a : I) (s : Finset α) (m : α → Finset I → Z → V) :
    int a (∑ i ∈ s, m i) = ∑ i ∈ s, int a (m i) :=
  map_sum (AddMonoidHom.mk' (int a) (int_add a)) m s

theorem ext_neg (a : I) (m : Finset I → Z → V) : ext a (-m) = -ext a m :=
  mul_neg _ _ _ _

theorem ext_sub (a : I) (m m' : Finset I → Z → V) : ext a (m - m') = ext a m - ext a m' :=
  mul_sub _ _ _ _ _

/-- A monomial of degree one as a product with a generator. -/
theorem single_singleton (a : I) (f : Z → V) : single {a} f = ext a (single ∅ f) := by
  rw [ext_single]
  simp

/-- Two generators anticommute. -/
theorem ext_ext [Fintype I] (a b : I) (m : Finset I → Z → V) :
    ext a (ext b m) = -ext b (ext a m) := by
  refine eq_of_single (fun m => ext a (ext b m)) (fun m => -ext b (ext a m))
    (fun _ _ => by rw [ext_add, ext_add]) (fun _ _ => by rw [ext_add, ext_add, neg_add])
    (fun A f => ?_) m
  have h0 : ∀ c : I, ext c (0 : Finset I → Z → V) = 0 := fun c => mul_zero _ _ _
  rw [ext_single b A f, ext_single a A f]
  by_cases hb : b ∈ A
  · rw [if_pos hb, h0]
    split_ifs with ha
    · rw [h0, neg_zero]
    · rw [ext_single, if_pos (Finset.mem_union_right _ hb), neg_zero]
  rw [if_neg hb, ext_single]
  by_cases ha : a ∈ A
  · rw [if_pos (Finset.mem_union_right _ ha), if_pos ha, h0, neg_zero]
  rw [if_neg ha, ext_single]
  by_cases hab : a = b
  · subst hab; simp
  rw [if_neg (by simp [hab, ha]), if_neg (by simp [Ne.symm hab, hb]), ← Finset.union_assoc,
    ← Finset.union_assoc, Finset.union_comm {b} {a}]
  funext T z
  by_cases hT : T = {a} ∪ {b} ∪ A
  · subst hT
    simp only [Pi.neg_apply, single_apply_self, Pi.smul_apply, smul_smul, ← neg_smul]
    congr 1
    have hab' : Disjoint ({a} : Finset I) {b} := Finset.disjoint_singleton.2 hab
    rw [shuffle_union_right {a} (Finset.disjoint_singleton_left.2 hb),
      shuffle_union_right {b} (Finset.disjoint_singleton_left.2 ha), shuffle_comm hab']
    simp only [Finset.card_singleton, mul_one, pow_one]
    ring
  · simp only [Pi.neg_apply, single_apply_ne hT, Pi.zero_apply, neg_zero]

/-- The value of a product of generators with a value of degree zero. -/
theorem mul_ext_ext_one [Fintype I] (p q : I) (x : Finset I → Z → V) :
    mul (LinearMap.lsmul ℂ V) LinearMap.id (ext p (ext q (single ∅ fun _ => (1 : ℂ)))) x =
      ext p (ext q x) := by
  rw [← ext_mul, ← ext_mul, single_empty_mul]
  congr 2
  funext T z
  simp

end Forms

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {K : Finset (Fin ℓ)}

theorem bracketForm_single_empty (a : Root n ℓ) (f : S.Point → W) :
    S.bracketForm a (Forms.single ∅ f) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Forms.int_single, if_neg (Finset.notMem_empty a)]
  simp [Forms.ext]

theorem lieForm_single (a : Root n ℓ) (A : Finset (Root n ℓ)) (f : S.Point → W) :
    S.lieForm ρ a (Forms.single A f) = Forms.single A (S.lie ρ a f) := by
  funext T
  by_cases h : T = A
  · subst h; simp [lieForm, Forms.single_apply_self]
  · simp [lieForm, Forms.single_apply_ne h]

/-- The differential of a value. -/
theorem ceOn_single_empty (f : S.Point → W) :
    S.ceOn ρ K (Forms.single ∅ f) = ∑ a ∈ Finset.univ.filter fun a : Root n ℓ => a.copy ∈ K,
      Forms.ext a (Forms.single ∅ (S.lie ρ a f)) :=
  Finset.sum_congr rfl fun a _ => by rw [lieForm_single, bracketForm_single_empty, sub_zero]

/-- The differential of a value times a generator. -/
theorem ceOn_ext_single_empty (b : Root n ℓ) (hb : b.copy ∈ K) (f : S.Point → W) :
    S.ceOn ρ K (Forms.ext b (Forms.single ∅ f)) =
      (∑ a ∈ Finset.univ.filter fun a : Root n ℓ => a.copy ∈ K,
        Forms.ext a (Forms.ext b (Forms.single ∅ (S.lie ρ a f)))) -
      ∑ j : {j : Fin n // b.row < j ∧ j < b.col}, Forms.ext (Root.mk b.copy b.row j j.2.1)
        (Forms.ext (Root.mk b.copy j b.col j.2.2) (Forms.single ∅ f)) := by
  rw [ceOn, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Forms.single_singleton, lieForm_single, Forms.single_singleton b]
  · rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Forms.single_singleton b, Forms.int_single, if_pos (Finset.mem_singleton_self b)]
      congr 2
      simp [Finset.erase_singleton]
    · intro a _ ha
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Forms.single_singleton b, Forms.int_single, if_neg (by simpa using ha)]
      simp [Forms.ext]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) h

/-- The square of the differential kills values. -/
theorem ceOn_ceOn_single_empty (hρ : IsRationalRep R₀ ρ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : S.ceOn ρ K (S.ceOn ρ K (Forms.single ∅ f)) = 0 := by
  classical
  set F := Finset.univ.filter fun a : Root n ℓ => a.copy ∈ K with hF
  have hmem : ∀ a, Forms.ext a (Forms.single ∅ (S.lie ρ a f)) ∈ S.cochains W := fun a =>
    ext_mem_cochains _ (single_mem_cochains _ (lie_mem_regularMaps hρ a hf))
  have hsum : S.ceOn ρ K (∑ b ∈ F, Forms.ext b (Forms.single ∅ (S.lie ρ b f))) =
      ∑ b ∈ F, S.ceOn ρ K (Forms.ext b (Forms.single ∅ (S.lie ρ b f))) := by
    induction F using Finset.induction with
    | empty => simpa using ceOn_zero hρ
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ceOn_add hρ (hmem i) (Submodule.sum_mem _ fun j _ => hmem j), ih]
  rw [ceOn_single_empty, ← hF, hsum,
    Finset.sum_congr rfl fun b hb => ceOn_ext_single_empty b (Finset.mem_filter.1 hb).2 _,
    Finset.sum_sub_distrib, ← hF]
  set P := ∑ b ∈ F, ∑ a ∈ F,
    Forms.ext a (Forms.ext b (Forms.single ∅ (S.lie ρ a (S.lie ρ b f)))) with hP
  set Q := ∑ b ∈ F, ∑ j : {j : Fin n // b.row < j ∧ j < b.col},
    Forms.ext (Root.mk b.copy b.row j j.2.1)
      (Forms.ext (Root.mk b.copy j b.col j.2.2) (Forms.single ∅ (S.lie ρ b f))) with hQ
  let E : Root n ℓ → Root n ℓ → (S.Point → W) → Finset (Root n ℓ) → S.Point → W :=
    fun a b g => Forms.ext a (Forms.ext b (Forms.single ∅ g))
  have hEsub : ∀ a b g g', E a b (g - g') = E a b g - E a b g' := by
    intro a b g g'
    have : Forms.single (∅ : Finset (Root n ℓ)) (g - g') =
        Forms.single ∅ g - Forms.single ∅ g' := by
      funext T
      by_cases h : T = ∅
      · subst h; simp [Forms.single_apply_self]
      · simp [Forms.single_apply_ne h]
    simp only [E, this, Forms.ext_sub]
  let C : Root n ℓ → Root n ℓ → S.Point → W := fun a b =>
    if h : a.Composes b then S.lie ρ (a.comp b h) f else 0
  have hswap : P = -∑ b ∈ F, ∑ a ∈ F, E a b (S.lie ρ b (S.lie ρ a f)) := by
    rw [hP, Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => Forms.ext_ext _ _ _
  have hCsum : ∑ b ∈ F, ∑ a ∈ F, E a b (C a b) = Q := by
    rw [hQ, ← Finset.sum_product', Finset.sum_sigma']
    rw [← Finset.sum_filter_of_ne (p := fun x : Root n ℓ × Root n ℓ => x.2.Composes x.1)]
    · refine Finset.sum_bij' (fun x hx => ⟨x.2.comp x.1 (Finset.mem_filter.1 hx).2,
          ⟨x.1.row, (Finset.mem_filter.1 hx).2.2 ▸ x.2.row_lt_col, x.1.row_lt_col⟩⟩)
        (fun y _ => (Root.mk y.1.copy y.2.1 y.1.col y.2.2.2,
          Root.mk y.1.copy y.1.row y.2.1 y.2.2.1)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, hF, Finset.mem_filter, true_and]
        have := (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2
        exact (Finset.mem_filter.1 this).2
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, hF, Finset.mem_filter,
          true_and] at hy
        simp only [hF, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          Root.Composes, and_self]
        simpa using hy
      · intro x hx
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hx).2
        exact Prod.ext (Root.ext' h₁ rfl rfl) (Root.ext' rfl rfl h₂.symm)
      · intro y _
        rfl
      · intro x hx
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hx).2
        simp only [E, C, dif_pos (Finset.mem_filter.1 hx).2]
        congr 2
        · exact Root.ext' rfl rfl h₂
        · exact Root.ext' h₁.symm rfl rfl
    · intro x _ hx
      by_contra h
      refine hx ?_
      simp [E, C, dif_neg h, Forms.ext, show Forms.single (∅ : Finset (Root n ℓ))
        (0 : S.Point → W) = 0 from funext fun T => by simp [Forms.single]]
  have hCsum' : ∑ b ∈ F, ∑ a ∈ F, E a b (C b a) = -Q := by
    rw [← hCsum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => Forms.ext_ext _ _ _
  have h2 : P + P = Q + Q := by
    calc P + P = P - ∑ b ∈ F, ∑ a ∈ F, E a b (S.lie ρ b (S.lie ρ a f)) := by
          conv_lhs => arg 2; rw [hswap]
          rw [sub_eq_add_neg]
      _ = ∑ b ∈ F, ∑ a ∈ F,
            E a b (S.lie ρ a (S.lie ρ b f) - S.lie ρ b (S.lie ρ a f)) := by
          simp only [hEsub, Finset.sum_sub_distrib]
          rfl
      _ = ∑ b ∈ F, ∑ a ∈ F, E a b (C a b - C b a) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            rw [lie_lie_sub hρ a b hf]
      _ = Q + Q := by
          simp only [hEsub, Finset.sum_sub_distrib, hCsum, hCsum', sub_neg_eq_add]
  have : (2 : ℂ) • (P - Q) = 0 := by
    rw [two_smul, sub_add_sub_comm, h2, sub_self]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- The differential of a scalar constant vanishes. -/
theorem ceOn_one : S.ceOn (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) K
    (Forms.single ∅ fun _ => (1 : ℂ)) = 0 := by
  rw [ceOn_single_empty]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a (fun _ => (1 : ℂ)) = 0 := by
    rw [lie, show (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
      (rootSubgroup a t) fun _ => (1 : ℂ)) = fun _ => fun _ => (1 : ℂ) from by funext t z; simp]
    exact curveDeriv_const _
  rw [this, ← Forms.single_singleton]
  funext T
  simp [Forms.single]

/-- The differential of a generator times a cochain. -/
theorem ceOn_ext (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.ceOn ρ K (Forms.ext a m) = (if a.copy ∈ K then
      -∑ j : {j : Fin n // a.row < j ∧ j < a.col}, Forms.ext (Root.mk a.copy a.row j j.2.1)
        (Forms.ext (Root.mk a.copy j a.col j.2.2) m) else 0) - Forms.ext a (S.ceOn ρ K m) := by
  have hB : ∀ h (c : ℂ) w, ρ h (LinearMap.lsmul ℂ W c w) =
      LinearMap.lsmul ℂ W ((1 : Representation ℂ (EquivGroup G n ℓ) ℂ) h c) (ρ h w) := by
    intro h c w; simp
  have h1 : (fun _ : S.Point => (1 : ℂ)) ∈ regularMaps S.ring ℂ := const_mem_regularMaps _
  show S.ceOn ρ K (Forms.mul _ _ _ m) = _
  rw [ceOn_mul (σ := LinearMap.id) isRationalRep_trivial hρ hρ _ hB (fun _ => rfl) (fun _ _ => rfl)
    (single_mem_cochains _ h1) hm]
  have hts : Forms.totalSign LinearMap.id
      (Forms.single ({a} : Finset (Root n ℓ)) fun _ : S.Point => (1 : ℂ)) =
      -Forms.single {a} fun _ => (1 : ℂ) := by
    rw [Forms.totalSign_single]
    funext T z
    by_cases h : T = {a}
    · subst h; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  rw [hts, Forms.neg_mul, sub_eq_add_neg]
  congr 1
  by_cases ha : a.copy ∈ K
  · rw [if_pos ha, Forms.single_singleton a, ceOn_ext_single_empty a ha,
      Finset.sum_eq_zero (fun b _ => ?_), zero_sub, Forms.neg_mul, Forms.sum_mul]
    · exact congrArg _ (Finset.sum_congr rfl fun j _ => Forms.mul_ext_ext_one _ _ _)
    · have : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) b (fun _ => (1 : ℂ)) = 0 := by
        rw [lie, show (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
          (rootSubgroup b t) fun _ => (1 : ℂ)) = fun _ => fun _ => (1 : ℂ) from by
            funext t z; simp]
        exact curveDeriv_const _
      rw [this, show Forms.single (∅ : Finset (Root n ℓ)) (0 : S.Point → ℂ) = 0 from
        funext fun T => by simp [Forms.single]]
      simp [Forms.ext]
  · rw [if_neg ha, show S.ceOn (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) K
        (Forms.single {a} fun _ => (1 : ℂ)) = 0 from ?_, Forms.zero_mul]
    rw [ceOn]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ∉ ({a} : Finset (Root n ℓ)) := fun h =>
      ha (Finset.mem_singleton.1 h ▸ (Finset.mem_filter.1 hb).2)
    have : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) b (fun _ => (1 : ℂ)) = 0 := by
      rw [lie, show (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
        (rootSubgroup b t) fun _ => (1 : ℂ)) = fun _ => fun _ => (1 : ℂ) from by
          funext t z; simp]
      exact curveDeriv_const _
    rw [lieForm_single, this, show Forms.single ({a} : Finset (Root n ℓ)) (0 : S.Point → ℂ) = 0 from
      funext fun T => by simp [Forms.single]]
    simp [bracketForm, Forms.int_single, hne, Forms.ext]

/-- The Chevalley–Eilenberg differential squares to zero. -/
theorem ceOn_ceOn (hρ : IsRationalRep R₀ ρ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S.ceOn ρ K (S.ceOn ρ K m) = 0 := by
  have hadd : ∀ {x y}, x ∈ S.cochains W → y ∈ S.cochains W →
      S.ceOn ρ K (S.ceOn ρ K (x + y)) = S.ceOn ρ K (S.ceOn ρ K x) + S.ceOn ρ K (S.ceOn ρ K y) :=
    fun hx hy => by
      rw [ceOn_add hρ hx hy, ceOn_add hρ (ceOn_mem_cochains hρ hx) (ceOn_mem_cochains hρ hy)]
  have hext : ∀ (a : Root n ℓ) {x}, x ∈ S.cochains W →
      S.ceOn ρ K (S.ceOn ρ K (Forms.ext a x)) = Forms.ext a (S.ceOn ρ K (S.ceOn ρ K x)) := by
    intro a x hx
    have hce := ceOn_mem_cochains (K := K) hρ hx
    have hbr : ∀ j : {j : Fin n // a.row < j ∧ j < a.col},
        Forms.ext (Root.mk a.copy a.row j j.2.1) (Forms.ext (Root.mk a.copy j a.col j.2.2) x) ∈
          S.cochains W := fun j => ext_mem_cochains _ (ext_mem_cochains _ hx)
    rw [ceOn_ext hρ a hx]
    by_cases ha : a.copy ∈ K
    · rw [if_pos ha, ceOn_sub hρ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => hbr j))
        (ext_mem_cochains _ hce), ceOn_ext hρ a hce, if_pos ha, sub_sub_eq_add_sub]
      have hs : S.ceOn ρ K (-∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          Forms.ext (Root.mk a.copy a.row j j.2.1) (Forms.ext (Root.mk a.copy j a.col j.2.2) x)) =
          -∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            Forms.ext (Root.mk a.copy a.row j j.2.1)
              (Forms.ext (Root.mk a.copy j a.col j.2.2) (S.ceOn ρ K x)) := by
        rw [ceOn_neg hρ (Submodule.sum_mem _ fun j _ => hbr j)]
        congr 1
        have hlin : S.ceOn ρ K (∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            Forms.ext (Root.mk a.copy a.row j j.2.1) (Forms.ext (Root.mk a.copy j a.col j.2.2) x)) =
            ∑ j : {j : Fin n // a.row < j ∧ j < a.col}, S.ceOn ρ K
              (Forms.ext (Root.mk a.copy a.row j j.2.1)
                (Forms.ext (Root.mk a.copy j a.col j.2.2) x)) := by
          induction (Finset.univ : Finset {j : Fin n // a.row < j ∧ j < a.col})
            using Finset.induction with
          | empty => simpa using ceOn_zero hρ
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi,
              ceOn_add hρ (hbr i) (Submodule.sum_mem _ fun j _ => hbr j), ih]
        rw [hlin]
        simp only [ceOn_ext hρ _ (ext_mem_cochains _ hx), ceOn_ext hρ _ hx,
          if_pos ha,
          Forms.ext_sub, Forms.ext_neg, Forms.ext_sum, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
        rw [sub_sub_eq_add_sub, sub_eq_add_neg, add_right_comm]
        convert zero_add _ using 2
        rw [neg_add_eq_zero, neg_neg, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij'
          (fun y _ => ⟨⟨y.2.1, y.2.2.1, y.2.2.2.trans y.1.2.2⟩, ⟨y.1.1, y.2.2.2, y.1.2.2⟩⟩)
          (fun y _ => ⟨⟨y.2.1, y.1.2.1.trans y.2.2.1, y.2.2.2⟩, ⟨y.1.1, y.1.2.1, y.2.2.1⟩⟩)
          ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp
      rw [hs]
      abel
    · rw [if_neg ha, zero_sub, ceOn_neg hρ (ext_mem_cochains _ hce), ceOn_ext hρ a hce,
        if_neg ha, zero_sub, neg_neg]
  rw [← Forms.sum_single m]
  suffices h : ∀ A, S.ceOn ρ K (S.ceOn ρ K (Forms.single A (m A))) = 0 by
    induction (Finset.univ : Finset (Finset (Root n ℓ))) using Finset.induction with
    | empty => simp [ceOn_zero hρ]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, hadd (single_mem_cochains _ (hm i))
        (Submodule.sum_mem _ fun j _ => single_mem_cochains _ (hm j)), h, ih, add_zero]
  intro A
  suffices h : ∀ g ∈ regularMaps S.ring W, S.ceOn ρ K (S.ceOn ρ K (Forms.single A g)) = 0 from
    h _ (hm A)
  induction A using Finset.induction with
  | empty => exact fun g hg => ceOn_ceOn_single_empty hρ hg
  | insert a s ha ih =>
    intro g hg
    have : Forms.single (insert a s) g =
        Forms.ext a (Forms.single s (Forms.shuffle {a} s • g)) := by
      rw [Forms.ext_single, if_neg ha, smul_smul, Forms.shuffle_mul_self, one_smul,
        ← Finset.insert_eq]
    rw [this, hext a (single_mem_cochains _ (Submodule.smul_mem _ _ hg)),
      ih _ (Submodule.smul_mem _ _ hg)]
    simp [Forms.ext]

end BorelSpace

end MatrixFactorization
