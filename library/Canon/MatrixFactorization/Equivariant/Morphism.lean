import Canon.MatrixFactorization.Equivariant.Linear

/-!
# Maps of spaces and forms pulled back along them

A map of spaces sends a space with `ℓ'` copies of the Borel subgroup to one with `ℓ` copies, along
an increasing choice of `ℓ` of the copies.  Cochains pull back along it, and pulling back commutes
with the Chevalley–Eilenberg differential and with fields.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

theorem Root.lt_iff {a b : Root n ℓ} :
    a < b ↔ a.copy < b.copy ∨ a.copy = b.copy ∧
      (a.row < b.row ∨ a.row = b.row ∧ a.col < b.col) := by
  show a.toLexTriple < b.toLexTriple ↔ _
  simp [Root.toLexTriple, Prod.Lex.toLex_lt_toLex]

/-- The roots of the chosen copies among all the roots. -/
def Root.mapCopy (c : Fin ℓ ↪o Fin ℓ') : Root n ℓ ↪ Root n ℓ' where
  toFun a := a.moveTo (c a.copy)
  inj' a b h := by
    have h' : a.moveTo (c a.copy) = b.moveTo (c b.copy) := h
    have h₁ : c a.copy = c b.copy := congrArg Root.copy h'
    have h₂ := congrArg Root.row h'
    have h₃ := congrArg Root.col h'
    exact Root.ext (c.injective h₁) h₂ h₃

theorem Root.mapCopy_strictMono (c : Fin ℓ ↪o Fin ℓ') :
    StrictMono (Root.mapCopy (n := n) c) := fun a b h => by
  rw [Root.lt_iff] at h ⊢
  show c a.copy < c b.copy ∨ c a.copy = c b.copy ∧ _
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (c.strictMono h)
  · exact Or.inr ⟨congrArg c h, h'⟩

/-- The projection of groups that keeps the chosen copies. -/
def restrictHom (G : Type) [Group G] (n : ℕ) (c : Fin ℓ ↪o Fin ℓ') :
    EquivGroup G n ℓ' →* EquivGroup G n ℓ where
  toFun h := (h.1, fun k => h.2.1 (c k), h.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem restrictHom_apply (c : Fin ℓ ↪o Fin ℓ') (h : EquivGroup G n ℓ') :
    restrictHom G n c h = (h.1, fun k => h.2.1 (c k), h.2.2) :=
  rfl

/-- The projection of strong groups that keeps the chosen copies. -/
def restrictStrong (G : Type) [Group G] (n : ℕ) (c : Fin ℓ ↪o Fin ℓ') :
    StrongGroup G n ℓ' →* StrongGroup G n ℓ where
  toFun s := (s.1, fun k => s.2.1 (c k), s.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrictHom_strongIncl (c : Fin ℓ ↪o Fin ℓ') (s : StrongGroup G n ℓ') :
    restrictHom G n c (strongIncl G n ℓ' s) = strongIncl G n ℓ (restrictStrong G n c s) :=
  rfl

theorem monomialWeight_map (c : Fin ℓ ↪o Fin ℓ') (U : Finset (Root n ℓ))
    (s : StrongGroup G n ℓ') :
    monomialWeight G (U.map (Root.mapCopy c)) s = monomialWeight G U (restrictStrong G n c s) := by
  simp [monomialWeight, Finset.prod_map]
  rfl

theorem restrictHom_rootSubgroup_map (c : Fin ℓ ↪o Fin ℓ') (a : Root n ℓ) (t : ℂ) :
    restrictHom G n c (rootSubgroup (Root.mapCopy c a) t) = rootSubgroup a t := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show Function.update (1 : Fin ℓ' → borelSubgroup n) (c a.copy) _ (c k) = _
  by_cases h : k = a.copy
  · subst h
    simp [rootSubgroup, Root.mapCopy]
    rfl
  · simp [rootSubgroup, Function.update_of_ne h, Function.update_of_ne (c.injective.ne h)]

theorem restrictHom_rootSubgroup_of_notMem (c : Fin ℓ ↪o Fin ℓ') {b : Root n ℓ'}
    (hb : b.copy ∉ Set.range c) (t : ℂ) : restrictHom G n c (rootSubgroup b t) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show Function.update (1 : Fin ℓ' → borelSubgroup n) b.copy _ (c k) = 1
  rw [Function.update_of_ne fun e => hb ⟨k, e⟩]
  rfl

theorem mem_equivGroupRing_comp_restrictHom (c : Fin ℓ ↪o Fin ℓ') {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h => f (restrictHom G n c h)) ∈ equivGroupRing R₀ n ℓ' := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(c p.1, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(c p.1, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  | algebraMap a => exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

namespace Forms

variable {I J : Type*} [LinearOrder I] [LinearOrder J] {e : I ↪ J}

theorem shuffle_map (he : StrictMono e) (A C : Finset I) :
    shuffle (A.map e) (C.map e) = shuffle A C := by
  unfold shuffle
  congr 1
  rw [← Finset.card_map (e.prodMap e) (s := (A ×ˢ C).filter fun p => p.2 < p.1)]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, h⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, he.lt_iff_lt.1 h⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, he h⟩

variable [Fintype I] {Z Z' : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- A form pulled back along a map of indices and a map of points. -/
def comap (e : I ↪ J) (π : Z' → Z) (m : Finset I → Z → V) : Finset J → Z' → V :=
  ∑ U, single (U.map e) fun z => m U (π z)

variable (π : Z' → Z)

omit [LinearOrder I] [Module ℂ V] in
theorem comap_add (m m' : Finset I → Z → V) : comap e π (m + m') = comap e π m + comap e π m' := by
  rw [comap, comap, comap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  funext T z
  by_cases h : T = U.map e
  · subst h; simp [single_apply_self]
  · simp [single_apply_ne h]

omit [LinearOrder I] [Module ℂ V] in
theorem comap_apply_map (m : Finset I → Z → V) (U : Finset I) :
    comap e π m (U.map e) = fun z => m U (π z) := by
  rw [comap, Finset.sum_apply, Finset.sum_eq_single U (fun U' _ h => single_apply_ne
      (fun he => h (Finset.map_injective e he).symm) _)
    (fun h => absurd (Finset.mem_univ U) h), single_apply_self]

omit [LinearOrder I] [Module ℂ V] in
theorem comap_apply_of_forall_ne (m : Finset I → Z → V) {T : Finset J}
    (h : ∀ U : Finset I, T ≠ U.map e) : comap e π m T = 0 := by
  rw [comap, Finset.sum_apply]
  exact Finset.sum_eq_zero fun U _ => single_apply_ne (h U) _

omit [Module ℂ V] in
theorem comap_single (A : Finset I) (g : Z → V) :
    comap e π (single A g) = single (A.map e) fun z => g (π z) := by
  rw [comap, Finset.sum_eq_single A (fun U _ h => ?_) (fun h => absurd (Finset.mem_univ A) h),
    single_apply_self]
  funext T
  rw [single_apply_ne h]
  by_cases hT : T = U.map e
  · subst hT; rw [single_apply_self]; rfl
  · rw [single_apply_ne hT]; rfl

theorem comap_mul (he : StrictMono e) (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)
    (x : Finset I → Z → V) (y : Finset I → Z → V') :
    comap e π (mul B σ x y) = mul B σ (comap e π x) (comap e π y) := by
  refine eq_of_single (fun x => comap e π (mul B σ x y))
    (fun x => mul B σ (comap e π x) (comap e π y))
    (fun _ _ => by rw [add_mul, comap_add]) (fun _ _ => by rw [comap_add, add_mul])
    (fun A f => ?_) x
  refine eq_of_single (fun y => comap e π (mul B σ (single A f) y))
    (fun y => mul B σ (comap e π (single A f)) (comap e π y))
    (fun _ _ => by rw [mul_add, comap_add]) (fun _ _ => by rw [comap_add, mul_add])
    (fun C g => ?_) y
  rw [comap_single, comap_single, mul_single, mul_single]
  by_cases h : Disjoint A C
  · rw [if_pos h, if_pos ((Finset.disjoint_map e).2 h), comap_single, ← Finset.map_union,
      shuffle_map he, Finset.card_map]
  · rw [if_neg h, if_neg fun h' => h ((Finset.disjoint_map e).1 h'), comap]
    exact Finset.sum_eq_zero fun U _ => funext fun T => by
      by_cases hT : T = U.map e
      · subst hT; rw [single_apply_self]; rfl
      · rw [single_apply_ne hT]; rfl

theorem comap_ext (he : StrictMono e) (a : I) (m : Finset I → Z → V) :
    comap e π (ext a m) = ext (e a) (comap e π m) := by
  rw [ext, comap_mul π he, comap_single, Finset.map_singleton]
  rfl

theorem comap_int (he : StrictMono e) (a : I) (m : Finset I → Z → V) :
    comap e π (int a m) = int (e a) (comap e π m) := by
  refine eq_of_single (fun m => comap e π (int a m)) (fun m => int (e a) (comap e π m))
    (fun _ _ => by rw [int_add, comap_add]) (fun _ _ => by rw [comap_add, int_add])
    (fun A f => ?_) m
  have hs : shuffle {e a} ((A.map e).erase (e a)) = shuffle {a} (A.erase a) := by
    rw [← Finset.map_erase, ← Finset.map_singleton e a, shuffle_map he]
  rw [int_single, comap_single, int_single]
  by_cases h : a ∈ A
  · rw [if_pos h, if_pos (Finset.mem_map_of_mem e h), comap_single, hs, Finset.map_erase]
    rfl
  · rw [if_neg h, if_neg (by simpa using h), comap]
    exact Finset.sum_eq_zero fun U _ => funext fun T => by
      by_cases hT : T = U.map e
      · subst hT; rw [single_apply_self]; rfl
      · rw [single_apply_ne hT]; rfl

omit [LinearOrder I] in
/-- A generator outside the chosen indices does not occur in a pulled back form. -/
theorem int_comap_of_notMem {b : J} (hb : b ∉ Set.range e)
    (m : Finset I → Z → V) : int b (comap e π m) = 0 := by
  funext T z
  simp only [int, Pi.zero_apply]
  split_ifs with h
  · rfl
  · rw [comap_apply_of_forall_ne π m, Pi.zero_apply, smul_zero]
    intro U hU
    have : b ∈ U.map e := hU ▸ Finset.mem_insert_self b T
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 this
    exact hb ⟨a, ha⟩

end Forms

namespace BorelSpace

/-- A map of spaces with an increasing choice of copies, compatible with the actions. -/
structure Morphism (S' : BorelSpace G R₀ n ℓ') (S : BorelSpace G R₀ n ℓ) where
  /-- The map of points. -/
  toFun : S'.Point → S.Point
  /-- The copies of the target among those of the source. -/
  copies : Fin ℓ ↪o Fin ℓ'
  regular : ∀ a ∈ S.ring, (fun z => a (toFun z)) ∈ S'.ring
  map_smul : ∀ (h : EquivGroup G n ℓ') (z : S'.Point),
    toFun (h • z) = restrictHom G n copies h • toFun z

namespace Morphism

variable {S' : BorelSpace G R₀ n ℓ'} {S : BorelSpace G R₀ n ℓ} (φ : Morphism S' S)
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- A representation pulled back to the larger group. -/
abbrev pullRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    Representation ℂ (EquivGroup G n ℓ') W :=
  ρ.comp (restrictHom G n φ.copies)

theorem isRationalRep_pullRep (hρ : IsRationalRep R₀ ρ) : IsRationalRep R₀ (φ.pullRep ρ) :=
  fun v => comp_mem_regularMaps (fun h => restrictHom G n φ.copies h)
    (fun _ ha => mem_equivGroupRing_comp_restrictHom φ.copies ha) (hρ v)

/-- A form on the target pulled back to the source. -/
abbrev comap (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ') → S'.Point → W :=
  Forms.comap (Root.mapCopy φ.copies) φ.toFun m

theorem comap_mem_cochains {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    φ.comap m ∈ S'.cochains W :=
  Submodule.sum_mem _ fun U _ =>
    single_mem_cochains _ (comp_mem_regularMaps φ.toFun φ.regular (hm U))

theorem lie_comap (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    S'.lie (φ.pullRep ρ) (Root.mapCopy φ.copies a) (fun z => f (φ.toFun z)) =
      fun z => S.lie ρ a f (φ.toFun z) := by
  have h := curveDeriv_linearMap (LinearMap.funLeft ℂ W φ.toFun) (curve_mem hρ a hf)
  calc S'.lie (φ.pullRep ρ) (Root.mapCopy φ.copies a) (fun z => f (φ.toFun z))
      = curveDeriv fun t =>
          LinearMap.funLeft ℂ W φ.toFun (S.mapRep ρ (rootSubgroup a t) f) := by
        rw [lie]
        congr 1
        funext t z
        simp only [mapRep_apply, LinearMap.funLeft_apply, φ.map_smul, map_inv,
          restrictHom_rootSubgroup_map, MonoidHom.coe_comp, Function.comp_apply]
    _ = _ := h

theorem lie_comap_of_notMem {b : Root n ℓ'} (hb : b.copy ∉ Set.range φ.copies)
    (f : S.Point → W) : S'.lie (φ.pullRep ρ) b (fun z => f (φ.toFun z)) = 0 := by
  rw [lie, show (fun t => S'.mapRep (φ.pullRep ρ) (rootSubgroup b t) fun z => f (φ.toFun z)) =
    fun _ => fun z => f (φ.toFun z) from ?_]
  · exact curveDeriv_const _
  funext t z
  simp only [mapRep_apply, φ.map_smul, map_inv, restrictHom_rootSubgroup_of_notMem _ hb, inv_one,
    one_smul, MonoidHom.coe_comp, Function.comp_apply, map_one, Module.End.one_apply]

omit [Module ℂ W] in
theorem comap_sum {α : Type*} (s : Finset α) (g : α → Finset (Root n ℓ) → S.Point → W) :
    φ.comap (∑ a ∈ s, g a) = ∑ a ∈ s, φ.comap (g a) :=
  map_sum (AddMonoidHom.mk' φ.comap (Forms.comap_add φ.toFun)) g s

omit [Module ℂ W] in
theorem comap_sub (x y : Finset (Root n ℓ) → S.Point → W) :
    φ.comap (x - y) = φ.comap x - φ.comap y :=
  map_sub (AddMonoidHom.mk' φ.comap (Forms.comap_add φ.toFun)) x y

theorem lieForm_comap (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S'.lieForm (φ.pullRep ρ) (Root.mapCopy φ.copies a) (φ.comap m) =
      φ.comap (S.lieForm ρ a m) := by
  funext T
  rw [lieForm]
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    rw [comap, comap, Forms.comap_apply_map, Forms.comap_apply_map]
    exact φ.lie_comap hρ a (hm U)
  · push Not at h
    rw [comap, comap, Forms.comap_apply_of_forall_ne _ _ h,
      Forms.comap_apply_of_forall_ne _ _ h]
    exact lie_zero _

theorem lieForm_comap_of_notMem {b : Root n ℓ'} (hb : b.copy ∉ Set.range φ.copies)
    (m : Finset (Root n ℓ) → S.Point → W) :
    S'.lieForm (φ.pullRep ρ) b (φ.comap m) = 0 := by
  funext T
  rw [lieForm, Pi.zero_apply]
  by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    rw [comap, Forms.comap_apply_map]
    exact φ.lie_comap_of_notMem hb (m U)
  · push Not at h
    rw [comap, Forms.comap_apply_of_forall_ne _ _ h]
    exact lie_zero _

theorem bracketForm_comap (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S'.bracketForm (Root.mapCopy φ.copies a) (φ.comap m) = φ.comap (S.bracketForm a m) := by
  have he := Root.mapCopy_strictMono (n := n) φ.copies
  rw [bracketForm, bracketForm, φ.comap_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comap, comap, Forms.comap_ext φ.toFun he, Forms.comap_ext φ.toFun he,
    Forms.comap_int φ.toFun he]
  rfl

/-- Pulling back commutes with the Chevalley–Eilenberg differential. -/
theorem ce_comap (hρ : IsRationalRep R₀ ρ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : S'.ce (φ.pullRep ρ) (φ.comap m) = φ.comap (S.ce ρ m) := by
  classical
  have he := Root.mapCopy_strictMono (n := n) φ.copies
  rw [ce, ce, ceOn, ceOn, φ.comap_sum,
    ← Finset.sum_subset (s₁ := (Finset.univ.filter fun a : Root n ℓ =>
      a.copy ∈ (Finset.univ : Finset (Fin ℓ))).map (Root.mapCopy φ.copies)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [φ.comap_sub, φ.lieForm_comap hρ a hm, φ.bracketForm_comap]
    congr 1
    exact (Forms.comap_ext φ.toFun he a _).symm
  · exact fun b _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro b _ hb
    have hb' : b.copy ∉ Set.range φ.copies := by
      rintro ⟨k, hk⟩
      have hmem : (⟨k, b.row, b.col, b.row_lt_col⟩ : Root n ℓ) ∈ Finset.univ.filter
          fun a : Root n ℓ => a.copy ∈ (Finset.univ : Finset (Fin ℓ)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      refine hb (Finset.mem_map.2 ⟨_, hmem, ?_⟩)
      exact Root.ext hk rfl rfl
    have hb'' : b ∉ Set.range (Root.mapCopy φ.copies) := by
      rintro ⟨a, rfl⟩
      exact hb' ⟨a.copy, rfl⟩
    rw [φ.lieForm_comap_of_notMem hb', bracketForm, Finset.sum_eq_zero fun j _ => ?_]
    · simp [Forms.ext]
    · rw [comap, Forms.int_comap_of_notMem _ hb'']
      simp [Forms.ext]

/-- Pulling back commutes with fields. -/
theorem act_comap (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) :
    S'.act σ σ' (φ.comap f) (φ.comap m) = φ.comap (S.act σ σ' f m) :=
  (Forms.comap_mul φ.toFun (Root.mapCopy_strictMono φ.copies) _ _ f m).symm

omit [Module ℂ W] in
theorem comap_single_empty (v : W) :
    φ.comap (Forms.single ∅ fun _ => v) = Forms.single ∅ fun _ => v := by
  rw [comap, Forms.comap_single, Finset.map_empty]

theorem isHomogeneous_comap {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W}
    {σ' : W' →ₗ[ℂ] W'} {p : ℤ} {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S'.IsHomogeneous (φ.pullRep ρ) σ (φ.pullRep ρ') σ' p (φ.comap f) where
  regular T w := by
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
    · obtain ⟨U, rfl⟩ := h
      simp only [comap, Forms.comap_apply_map]
      exact comp_mem_regularMaps φ.toFun φ.regular (hf.regular U w)
    · push Not at h
      simp only [comap, Forms.comap_apply_of_forall_ne _ _ h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
    · obtain ⟨U, rfl⟩ := h
      simp only [comap, Forms.comap_apply_map, Finset.card_map]
      exact hf.parity U _ w
    · push Not at h
      simp [comap, Forms.comap_apply_of_forall_ne _ _ h]
  equivariant s T z w := by
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
    · obtain ⟨U, rfl⟩ := h
      simp only [comap, Forms.comap_apply_map, φ.map_smul, monomialWeight_map,
        restrictHom_strongIncl, MonoidHom.coe_comp, Function.comp_apply]
      exact hf.equivariant (restrictStrong G n φ.copies s) U _ w
    · push Not at h
      simp [comap, Forms.comap_apply_of_forall_ne _ _ h]

end Morphism

end BorelSpace

end MatrixFactorization
