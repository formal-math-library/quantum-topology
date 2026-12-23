/-
Maps between groups of closed Seifert fibrations: mirror and order of the pairs.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Mathlib.GroupTheory.Perm.Closure

/-!
# Maps of closed Seifert groups

The relators of a Seifert group say that a family of elements, one for each generator and one for
the fibre, conjugates, closes up and has powers at the cones as prescribed.  So inverting the
fibre passes to the mirror symbol, and exchanging two neighbouring cones, the first conjugated
past the second, passes to the symbol with the two pairs exchanged.

## Main results

* `LowDimensionalTopology.ClosedFibred.exists_seifertEquiv`: isomorphisms from values on the generators.
* `LowDimensionalTopology.ClosedFibred.exists_mirrorEquiv`: the mirror.
* `LowDimensionalTopology.ClosedFibred.nonempty_equiv_perm`: the order of the pairs.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.ClosedFibred

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The relations of a Seifert group in a family of elements. -/
structure IsSeifertFamily {G : Type*} [Group G] (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ)
    (f : Option (Gen ε g r) → G) : Prop where
  /-- Conjugation of the fibre. -/
  conj : ∀ a, f (some a) * f none * (f (some a))⁻¹ = f none ^ (baseSign a : ℤ)
  /-- The relator of the base. -/
  base : (List.ofFn fun i => f (some (cone i))).prod *
    FreeGroup.lift (f ∘ some) (surfaceWord ε g r) = f none ^ b
  /-- The powers at the cones. -/
  powers : ∀ i, f (some (cone i)) ^ α i * f none ^ β i = 1

/-- A lifted word in a family. -/
theorem lift_liftWord {G : Type*} [Group G] (f : Option (Gen ε g r) → G)
    (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift f (liftWord W) = FreeGroup.lift (f ∘ some) W :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord)
    (FreeGroup.lift (f ∘ some)) fun a => by simp [liftWord]) W

/-- The relator of the base in a family. -/
theorem lift_baseWord {G : Type*} [Group G] (f : Gen ε g r → G) :
    FreeGroup.lift f (baseWord ε g r) =
      (List.ofFn fun i => f (cone i)).prod * FreeGroup.lift f (surfaceWord ε g r) := by
  rw [baseWord, map_mul, map_list_prod, List.map_map, List.ofFn_eq_map]
  simp [Function.comp_def]

/-- A family with the relations gives a homomorphism. -/
theorem IsSeifertFamily.lift_eq_one {G : Type*} [Group G] {f : Option (Gen ε g r) → G}
    (hf : IsSeifertFamily α β b f) {W : FreeGroup (Option (Gen ε g r))}
    (hW : W ∈ seifertRels ε g α β b) : FreeGroup.lift f W = 1 := by
  rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · simp only [map_mul, map_inv, map_zpow, fibreGen, FreeGroup.lift_apply_of, hf.conj]
    rw [zpow_neg, mul_inv_cancel]
  · rw [map_mul, map_zpow, lift_liftWord, lift_baseWord]
    simp only [Function.comp_apply, fibreGen, FreeGroup.lift_apply_of, hf.base]
    rw [zpow_neg, mul_inv_cancel]
  · rw [map_mul, map_zpow, lift_liftWord, coneWord, map_pow]
    simpa [fibreGen] using hf.powers i

/-- The homomorphism of a family. -/
def IsSeifertFamily.hom {G : Type*} [Group G] {f : Option (Gen ε g r) → G}
    (hf : IsSeifertFamily α β b f) : SeifertGroup ε g α β b →* G :=
  PresentedGroup.toGroup (f := f) fun _ hW => hf.lift_eq_one hW

/-- The homomorphism on the generators. -/
theorem IsSeifertFamily.hom_of {G : Type*} [Group G] {f : Option (Gen ε g r) → G}
    (hf : IsSeifertFamily α β b f) (a : Option (Gen ε g r)) :
    hf.hom (PresentedGroup.of a) = f a :=
  PresentedGroup.toGroup.of _

/-- The generators form a family. -/
theorem isSeifertFamily_of :
    IsSeifertFamily α β b
      (PresentedGroup.of : Option (Gen ε g r) → SeifertGroup ε g α β b) := by
  have hlift : ∀ W : FreeGroup (Option (Gen ε g r)), FreeGroup.lift
      (PresentedGroup.of : _ → SeifertGroup ε g α β b) W = PresentedGroup.mk _ W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
      (PresentedGroup.mk _) fun _ => FreeGroup.lift_apply_of) W
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · have h := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b) (Or.inl ⟨a, rfl⟩)
    simp only [map_mul, map_inv, map_zpow, zpow_neg, mul_inv_eq_one] at h
    exact h
  · have h := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
      (Or.inr (Set.mem_insert _ _))
    rw [← hlift, map_mul, map_zpow, lift_liftWord, lift_baseWord, zpow_neg, mul_inv_eq_one] at h
    simpa [fibreGen] using h
  · have h := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    simpa [coneWord, liftWord, fibreGen, PresentedGroup.of] using h

/-- The cones commute with the fibre. -/
theorem commute_cone_fibre (i : Fin r) :
    Commute (PresentedGroup.of (some (cone i)) : SeifertGroup ε g α β b)
      (PresentedGroup.of none) := by
  have h := (isSeifertFamily_of (α := α) (β := β) (b := b)).conj (cone (ε := ε) (g := g) i)
  simp only [baseSign, Units.val_one, zpow_one, mul_inv_eq_iff_eq_mul] at h
  exact h

variable {r' : ℕ} {ε' : Bool} {g' : ℕ} {α' : Fin r' → ℕ} {β' : Fin r' → ℤ} {b' : ℤ}

/-- **Isomorphisms from values on the generators.** -/
theorem exists_seifertEquiv
    {f : Option (Gen ε g r) → SeifertGroup ε' g' α' β' b'}
    {k : Option (Gen ε' g' r') → SeifertGroup ε g α β b}
    (hf : IsSeifertFamily α β b f) (hk : IsSeifertFamily α' β' b' k)
    (hkf : ∀ a, hk.hom (f a) = PresentedGroup.of a)
    (hfk : ∀ a, hf.hom (k a) = PresentedGroup.of a) :
    ∃ φ : SeifertGroup ε g α β b ≃* SeifertGroup ε' g' α' β' b',
      ∀ a, φ (PresentedGroup.of a) = f a :=
  ⟨hf.hom.toMulEquiv hk.hom (PresentedGroup.ext fun a => by simp [hf.hom_of, hkf])
    (PresentedGroup.ext fun a => by simp [hk.hom_of, hfk]), fun a => hf.hom_of a⟩

/-- The product of a family times a central element. -/
theorem prod_ofFn_mul_const {G : Type*} [Group G] {n : ℕ} (c : Fin n → G) {h : G}
    (hc : ∀ i, Commute (c i) h) :
    (List.ofFn fun i => c i * h).prod = (List.ofFn c).prod * h ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ih _ fun i => hc i.succ, pow_succ']
    have : Commute h (List.ofFn fun i => c i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact (hc i.succ).symm
    rw [mul_assoc, mul_assoc, ← mul_assoc h, this.eq, mul_assoc]

/-- The values of the generators in the mirror. -/
def mirrorGen (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    Option (Gen ε g r) → SeifertGroup ε g α β b
  | none => (PresentedGroup.of none)⁻¹
  | some (Sum.inl i) => PresentedGroup.of (some (cone i)) * PresentedGroup.of none
  | some (Sum.inr p) => PresentedGroup.of (some (Sum.inr p))

/-- The mirror family. -/
theorem isSeifertFamily_mirror {γ : Fin r → ℤ} {c : ℤ} (hγ : ∀ i, γ i = α i - β i)
    (hc : c = -b - r) : IsSeifertFamily α γ c (mirrorGen ε g α β b) := by
  have h₀ := isSeifertFamily_of (ε := ε) (g := g) (α := α) (β := β) (b := b)
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · rcases a with i | p
    · simp only [mirrorGen, baseSign, Units.val_one, zpow_one, mul_inv_rev]
      rw [mul_inv_cancel_right, ← mul_assoc, mul_inv_eq_iff_eq_mul,
        ((commute_cone_fibre i).inv_right).eq]
    · have h := h₀.conj (Sum.inr p)
      simp only [mirrorGen]
      rw [← conj_inv, h, inv_zpow']
      simp [zpow_neg]
  · have hs : FreeGroup.lift (mirrorGen ε g α β b ∘ some) (surfaceWord ε g r) =
        FreeGroup.lift ((PresentedGroup.of : _ → SeifertGroup ε g α β b) ∘ some)
          (surfaceWord ε g r) := by
      cases ε <;> simp [surfaceWord, map_list_prod, List.map_map, Function.comp_def, mirrorGen]
    rw [hs]
    simp only [mirrorGen]
    rw [prod_ofFn_mul_const _ fun i => commute_cone_fibre i]
    have hcomm : Commute ((PresentedGroup.of none : SeifertGroup ε g α β b) ^ r)
        (FreeGroup.lift ((PresentedGroup.of : _ → SeifertGroup ε g α β b) ∘ some)
          (surfaceWord ε g r)) := by
      rw [← lift_liftWord]
      have e : FreeGroup.lift (PresentedGroup.of : _ → SeifertGroup ε g α β b)
          (liftWord (surfaceWord ε g r)) = PresentedGroup.mk _ (liftWord (surfaceWord ε g r)) :=
        DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
          (PresentedGroup.mk _) fun _ => FreeGroup.lift_apply_of) _
      rw [e]
      have h := conj_fibre (PresentedGroup.mk (seifertRels ε g α β b)
        (liftWord (surfaceWord ε g r)))
      rw [toOrbifold_mk_liftWord, orbifoldSign_mk,
        show wordSign ε g r (surfaceWord ε g r) = 1 from lift_baseSign_surfaceWord,
        Units.val_one, zpow_one, mul_inv_eq_iff_eq_mul] at h
      exact (Commute.pow_right h r).symm
    rw [mul_assoc, hcomm.eq, ← mul_assoc, h₀.base, ← zpow_natCast, ← zpow_add, hc, inv_zpow',
      show (b : ℤ) + r = -(-b - r) by ring]
  · simp only [mirrorGen]
    rw [(commute_cone_fibre i).mul_pow, inv_zpow', mul_assoc,
        ← zpow_natCast (PresentedGroup.of none),
      ← zpow_add, hγ, show (α i : ℤ) + -(α i - β i) = β i by ring]
    exact h₀.powers i

/-- **The mirror.** -/
theorem exists_mirrorEquiv {γ : Fin r → ℤ} {c : ℤ} (hγ : ∀ i, γ i = α i - β i)
    (hc : c = -b - r) :
    ∃ φ : SeifertGroup ε g α β b ≃* SeifertGroup ε g α γ c,
      ∀ a, φ (PresentedGroup.of a) = mirrorGen ε g α γ c a := by
  have hf : IsSeifertFamily α β b (mirrorGen ε g α γ c) :=
    isSeifertFamily_mirror (fun i => by rw [hγ]; ring) (by rw [hc]; ring)
  have hk : IsSeifertFamily α γ c (mirrorGen ε g α β b) := isSeifertFamily_mirror hγ hc
  refine exists_seifertEquiv hf hk (fun a => ?_) fun a => ?_ <;>
    rcases a with _ | (i | p) <;> simp [mirrorGen, IsSeifertFamily.hom_of]

/-- Products that differ at two neighbours with the same product are equal. -/
theorem prod_ofFn_congr_pair {G : Type*} [Group G] {n : ℕ} (f k : Fin (n + 1) → G) (i : Fin n)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → f j = k j)
    (hi : f i.castSucc * f i.succ = k i.castSucc * k i.succ) :
    (List.ofFn f).prod = (List.ofFn k).prod := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc,
        List.ofFn_succ (f := k), List.ofFn_succ (f := fun i => k i.succ), List.prod_cons,
        List.prod_cons, ← mul_assoc]
      have e : ∀ j : Fin n, f j.succ.succ = k j.succ.succ := fun j =>
        h _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      simpa [e] using hi
    | succ i =>
      rw [List.ofFn_succ, List.ofFn_succ (f := k), List.prod_cons, List.prod_cons,
        h 0 (Ne.symm (by simp [Fin.ext_iff])) (Ne.symm (by simp [Fin.ext_iff]))]
      congr 1
      refine ih (fun j => f j.succ) (fun j => k j.succ) i (fun j h1 h2 => h _ ?_ ?_) ?_
      · simpa [Fin.castSucc_succ, Fin.ext_iff] using h1
      · simpa [Fin.ext_iff] using h2
      · simpa [Fin.castSucc_succ] using hi

/-- **Two neighbouring pairs exchange.** -/
theorem nonempty_equiv_swap {n : ℕ} (α : Fin (n + 1) → ℕ) (β : Fin (n + 1) → ℤ) (b : ℤ)
    (i : Fin n) :
    Nonempty (SeifertGroup ε g (α ∘ Equiv.swap i.castSucc i.succ)
      (β ∘ Equiv.swap i.castSucc i.succ) b ≃* SeifertGroup ε g α β b) := by
  set σ := Equiv.swap i.castSucc i.succ with hσ
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  -- the two families
  let c : Fin (n + 1) → SeifertGroup ε g α β b := fun j => PresentedGroup.of (some (cone j))
  let c' : Fin (n + 1) → SeifertGroup ε g (α ∘ σ) (β ∘ σ) b := fun j =>
    PresentedGroup.of (some (cone j))
  let F : Fin (n + 1) → SeifertGroup ε g α β b := fun j =>
    if j = i.castSucc then c i.castSucc * c i.succ * (c i.castSucc)⁻¹
    else if j = i.succ then c i.castSucc else c j
  let K : Fin (n + 1) → SeifertGroup ε g (α ∘ σ) (β ∘ σ) b := fun j =>
    if j = i.castSucc then c' i.succ
    else if j = i.succ then (c' i.succ)⁻¹ * c' i.castSucc * c' i.succ else c' j
  let f : Option (Gen ε g (n + 1)) → SeifertGroup ε g α β b := fun a => match a with
    | none => PresentedGroup.of none
    | some (Sum.inl j) => F j
    | some (Sum.inr p) => PresentedGroup.of (some (Sum.inr p))
  let k : Option (Gen ε g (n + 1)) → SeifertGroup ε g (α ∘ σ) (β ∘ σ) b := fun a => match a with
    | none => PresentedGroup.of none
    | some (Sum.inl j) => K j
    | some (Sum.inr p) => PresentedGroup.of (some (Sum.inr p))
  have hFc : ∀ j, Commute (F j) (PresentedGroup.of none) := fun j => by
    simp only [F, c]
    split_ifs
    · exact ((commute_cone_fibre _).mul_left (commute_cone_fibre _)).mul_left
        (commute_cone_fibre _).inv_left
    all_goals exact commute_cone_fibre _
  have hKc : ∀ j, Commute (K j) (PresentedGroup.of none) := fun j => by
    simp only [K, c']
    split_ifs
    · exact commute_cone_fibre _
    · exact ((commute_cone_fibre _).inv_left.mul_left (commute_cone_fibre _)).mul_left
        (commute_cone_fibre _)
    · exact commute_cone_fibre _
  have hf : IsSeifertFamily (α ∘ σ) (β ∘ σ) b f := by
    refine ⟨fun a => ?_, ?_, fun j => ?_⟩
    · rcases a with j | p
      · simp only [f, baseSign, Units.val_one, zpow_one, (hFc j).eq, mul_inv_cancel_right]
      · exact isSeifertFamily_of.conj (Sum.inr p)
    · have hs : FreeGroup.lift (f ∘ some) (surfaceWord ε g (n + 1)) =
          FreeGroup.lift ((PresentedGroup.of : _ → SeifertGroup ε g α β b) ∘ some)
            (surfaceWord ε g (n + 1)) := by
        cases ε <;> simp [surfaceWord, map_list_prod, List.map_map, Function.comp_def, f]
      rw [hs, ← (isSeifertFamily_of (α := α) (β := β) (b := b)).base]
      congr 1
      refine prod_ofFn_congr_pair _ _ i (fun j h1 h2 => by simp [f, F, c, h1, h2]) ?_
      simp [f, F, c, hne.symm]
    · show F j ^ α (σ j) * PresentedGroup.of none ^ β (σ j) = 1
      simp only [F, c]
      split_ifs with h1 h2
      · subst h1
        have h := isSeifertFamily_of.powers (ε := ε) (g := g) (α := α) (β := β) (b := b) i.succ
        rw [hσ, Equiv.swap_apply_left, conj_pow, mul_assoc,
          ((commute_cone_fibre i.castSucc).inv_left.zpow_right _).eq, ← mul_assoc, mul_assoc
            (PresentedGroup.of (some (cone i.castSucc))), h, mul_one, mul_inv_cancel]
      · subst h2
        rw [hσ, Equiv.swap_apply_right]
        exact isSeifertFamily_of.powers _
      · rw [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact isSeifertFamily_of.powers _
  have hk : IsSeifertFamily α β b k := by
    refine ⟨fun a => ?_, ?_, fun j => ?_⟩
    · rcases a with j | p
      · simp only [k, baseSign, Units.val_one, zpow_one, (hKc j).eq, mul_inv_cancel_right]
      · exact isSeifertFamily_of.conj (Sum.inr p)
    · have hs : FreeGroup.lift (k ∘ some) (surfaceWord ε g (n + 1)) =
          FreeGroup.lift ((PresentedGroup.of : _ → SeifertGroup ε g (α ∘ σ) (β ∘ σ) b) ∘ some)
            (surfaceWord ε g (n + 1)) := by
        cases ε <;> simp [surfaceWord, map_list_prod, List.map_map, Function.comp_def, k]
      rw [hs, ← (isSeifertFamily_of (α := α ∘ σ) (β := β ∘ σ) (b := b)).base]
      congr 1
      refine prod_ofFn_congr_pair _ _ i (fun j h1 h2 => by simp [k, K, c', h1, h2]) ?_
      simp [k, K, c', hne.symm, mul_assoc]
    · show K j ^ α j * PresentedGroup.of none ^ β j = 1
      have hp := fun l => (isSeifertFamily_of (ε := ε) (g := g) (α := α ∘ σ) (β := β ∘ σ)
        (b := b)).powers l
      simp only [K, c']
      split_ifs with h1 h2
      · subst h1
        simpa [hσ] using hp i.succ
      · subst h2
        have h := hp i.castSucc
        simp only [Function.comp_apply, hσ, Equiv.swap_apply_left] at h
        set x : SeifertGroup ε g (α ∘ σ) (β ∘ σ) b := PresentedGroup.of (some (cone i.succ)) with hx
        rw [show x⁻¹ * PresentedGroup.of (some (cone i.castSucc)) * x =
          x⁻¹ * PresentedGroup.of (some (cone i.castSucc)) * x⁻¹⁻¹ by rw [inv_inv], conj_pow,
          inv_inv, mul_assoc, ((commute_cone_fibre i.succ).zpow_right _).eq, ← mul_assoc,
          mul_assoc x⁻¹, h, mul_one, inv_mul_cancel]
      · simpa [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hp j
  refine (exists_seifertEquiv hf hk (fun a => ?_) fun a => ?_).elim fun φ _ => ⟨φ⟩
  · rcases a with _ | (j | p)
    · exact hk.hom_of none
    · show hk.hom (F j) = _
      simp only [F, c]
      split_ifs with h1 h2
      · subst h1
        rw [map_mul, map_mul, map_inv, hk.hom_of, hk.hom_of]
        simp [k, K, c', hne.symm, mul_assoc]
      · subst h2
        simp [hk.hom_of, k, K, c']
      · simp [hk.hom_of, k, K, c', h1, h2]
    · exact hk.hom_of _
  · rcases a with _ | (j | p)
    · exact hf.hom_of none
    · show hf.hom (K j) = _
      simp only [K, c']
      split_ifs with h1 h2
      · subst h1
        simp [hf.hom_of, f, F, c, hne.symm]
      · subst h2
        rw [map_mul, map_mul, map_inv, hf.hom_of, hf.hom_of]
        simp [f, F, c, hne.symm, mul_assoc]
      · simp [hf.hom_of, f, F, c, h1, h2]
    · exact hf.hom_of _

/-- **The order of the pairs does not matter.** -/
theorem nonempty_equiv_perm (b : ℤ) (σ : Equiv.Perm (Fin r)) :
    ∀ (α : Fin r → ℕ) (β : Fin r → ℤ),
      Nonempty (SeifertGroup ε g (α ∘ σ) (β ∘ σ) b ≃* SeifertGroup ε g α β b) := by
  obtain _ | n := r
  · intro α β
    rw [Subsingleton.elim σ 1]
    exact ⟨MulEquiv.refl _⟩
  have hmem : σ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun α β => nonempty_equiv_swap α β b i
  | one => exact fun α β => ⟨MulEquiv.refl _⟩
  | mul x y _ _ hx hy =>
    intro α β
    obtain ⟨e₁⟩ := hy (α ∘ x) (β ∘ x)
    obtain ⟨e₂⟩ := hx α β
    exact ⟨e₁.trans e₂⟩

end LowDimensionalTopology.ClosedFibred
