import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.GerbeClasses

/-!
# Powers of Chern classes

Every class on a trivial gerbe can be divided with remainder by a power of the Chern class of the
new character.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.pow`: the powers of the Chern class of a character.

## Main results

* `WebsterWilliamson.QuotientStack.gerbe.existsUnique_pow`: division with remainder.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

noncomputable section

theorem StatementNotions.EtaleCohomology.ext_sub_comp {C : Type*} [Category* C] [Abelian C]
    [HasExt.{w} C] {X Y Z : C} {a b n : ℕ} (x y : Ext X Y a) (z : Ext Y Z b) (h : a + b = n) :
    (x - y).comp z h = x.comp z h - y.comp z h :=
  map_sub (z.postcomp X h) x y

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k}

/-- The powers of the Chern class of a character. -/
def ChernClasses.pow (χ : Character S) : ∀ (i : ℕ) {b b' : ℤ} (_ : b + i = b'),
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') (2 * i)
  | 0, b, _, h => Ext.mk₀ (eqToHom (congrArg (constantSheaf F ℓ ∅) ((add_zero b).symm.trans h)))
  | i + 1, _, _, h => (c.chern χ rfl).comp (pow χ i (by rw [← h]; push_cast; ring)) (by ring)

namespace ChernClasses

variable {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {b b' b'' : ℤ} {m n p : ℕ}
  (χ : Character S)

theorem comp_pow_zero (x : Ext P (constantSheaf F ℓ ∅ b) n) :
    x.comp (c.pow χ 0 (add_zero b)) (add_zero n) = x :=
  Ext.comp_mk₀_id x

theorem comp_pow_succ {i : ℕ} (hb : b + (i + 1 : ℕ) = b'') (hn : n + 2 * (i + 1) = p)
    (hb' : b + 1 = b') (hb'' : b' + i = b'') (hm : n + 2 = m) (hp : m + 2 * i = p)
    (x : Ext P (constantSheaf F ℓ ∅ b) n) : x.comp (c.pow χ (i + 1) hb) hn =
      (x.comp (c.chern χ hb') hm).comp (c.pow χ i hb'') hp := by
  subst hb' hm
  exact (Ext.comp_assoc x _ _ _ _ (by lia)).symm

theorem comp_pow_one (hb : b + (1 : ℕ) = b') (hn : n + 2 * 1 = p) (hb' : b + 1 = b')
    (x : Ext P (constantSheaf F ℓ ∅ b) n) :
    x.comp (c.pow χ 1 hb) hn = x.comp (c.chern χ hb') hn := by
  subst hb' hn
  exact (c.comp_pow_succ χ _ _ rfl (add_zero _) rfl rfl x).trans (c.comp_pow_zero χ _)

/-- The multiples of a power of the Chern class of a character. -/
def IsMultiple (i : ℕ) (x : Ext P (constantSheaf F ℓ ∅ b) n) : Prop :=
  x = 0 ∨ ∃ (a : ℤ) (m : ℕ) (h : a + i = b) (h' : m + 2 * i = n)
    (y : Ext P (constantSheaf F ℓ ∅ a) m), y.comp (c.pow χ i h) h' = x

variable {c χ} {i : ℕ} {x y : Ext P (constantSheaf F ℓ ∅ b) n}

theorem IsMultiple.add (hx : c.IsMultiple χ i x) (hy : c.IsMultiple χ i y) :
    c.IsMultiple χ i (x + y) := by
  obtain rfl | ⟨a, m, h, h', x, rfl⟩ := hx
  · rwa [zero_add]
  obtain rfl | ⟨a', m', g, g', y, rfl⟩ := hy
  · rw [add_zero]
    exact .inr ⟨a, m, h, h', x, rfl⟩
  obtain rfl : a = a' := by lia
  obtain rfl : m = m' := by lia
  exact .inr ⟨a, m, h, h', x + y, Ext.add_comp _ _ _ _⟩

theorem IsMultiple.of_succ (hx : c.IsMultiple χ (i + 1) x) : c.IsMultiple χ i x := by
  obtain rfl | ⟨a, m, h, h', x, rfl⟩ := hx
  · exact .inl rfl
  · exact .inr ⟨a + 1, m + 2, by rw [← h]; push_cast; ring, by lia, _,
      (c.comp_pow_succ χ h h' rfl _ rfl _ x).symm⟩

end ChernClasses

variable [IsAlgClosed F] {b b' : ℤ} {n : ℕ}

/-- The classes with restriction zero to a line bundle without its zero section, in all degrees. -/
theorem Map.IsPuncture.isMultiple_one_iff {U T : QuotientStack k} {σ : Map U T} {ψ : Character T}
    (h : σ.IsPuncture ψ) {P : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    (x : Ext P (constantSheaf F ℓ ∅ b) n) :
    c.IsMultiple ψ 1 x ↔ x.mapExactFunctor (inverseImage h.isSmooth ℤ_[ℓ]) = 0 := by
  constructor
  · rintro (rfl | ⟨a, m, ha, rfl, y, rfl⟩)
    · exact Ext.mapExactFunctor_zero ..
    · exact (h.mapExactFunctor_eq_zero_iff c (by simpa using ha) _).2
        ⟨y, (c.comp_pow_one ψ ha rfl _ y).symm⟩
  · intro hx
    match n, x, hx with
    | 0, x, hx => exact .inl ((map_eq_zero_iff _ (h.bijective_zero c b).injective).1 hx)
    | 1, x, hx => exact .inl ((map_eq_zero_iff _ (h.injective_one c b)).1 hx)
    | n + 2, x, hx =>
      obtain ⟨y, rfl⟩ := (h.mapExactFunctor_eq_zero_iff c (Int.sub_add_cancel b 1) x).1 hx
      exact .inr ⟨b - 1, n, by simp, rfl, y, c.comp_pow_one ψ _ rfl _ y⟩

namespace gerbe

variable {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
  (e : (inverseImage (isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P)

include e

/-- The product with a power of the Chern class of the new character is injective. -/
theorem eq_zero_of_comp_pow {i : ℕ} (h : b + i = b') {m : ℕ} (hm : n + 2 * i = m)
    (y : Ext P (constantSheaf F ℓ ∅ b) n) (hy : y.comp (c.pow (character S) i h) hm = 0) :
    y = 0 := by
  induction i generalizing b n with
  | zero =>
    obtain rfl : b = b' := (add_zero b).symm.trans h
    subst hm
    exact (c.comp_pow_zero _ y).symm.trans hy
  | succ i ih =>
    rw [c.comp_pow_succ _ h hm rfl (by rw [← h]; push_cast; ring) rfl (by lia)] at hy
    exact eq_zero_of_comp_character c e rfl rfl y (ih _ _ _ hy)

theorem isMultiple_succ_iff {i : ℕ} (h : b + i = b') {m : ℕ} (hm : n + 2 * i = m)
    (y : Ext P (constantSheaf F ℓ ∅ b) n) :
    c.IsMultiple (character S) (i + 1) (y.comp (c.pow (character S) i h) hm) ↔
      c.IsMultiple (character S) 1 y := by
  constructor
  · rintro (hy | ⟨a, l, ha, hl, w, hw⟩)
    · exact .inl (eq_zero_of_comp_pow c e h hm y hy)
    · obtain rfl : a + 1 = b := by push_cast at ha; lia
      obtain rfl : l + 2 = n := by lia
      rw [c.comp_pow_succ _ ha hl rfl h rfl hm] at hw
      refine .inr ⟨a, l, by simp, rfl, w, (c.comp_pow_one _ _ _ rfl w).trans (sub_eq_zero.1 ?_)⟩
      refine eq_zero_of_comp_pow c e h hm _ ?_
      exact (ext_sub_comp _ _ _ _).trans (sub_eq_zero.2 hw)
  · rintro (rfl | ⟨a, l, ha, hl, w, rfl⟩)
    · exact .inl (Ext.zero_comp ..)
    · obtain rfl : a + 1 = b := by simpa using ha
      subst hl
      refine .inr ⟨a, l, by rw [← h]; push_cast; ring, by lia, w, ?_⟩
      rw [c.comp_pow_one _ _ _ rfl, c.comp_pow_succ _ _ _ rfl h rfl hm]

/-- Every class differs from a unique inverse image by a multiple of the Chern class. -/
theorem existsUnique_isMultiple_sub (w : Ext P (constantSheaf F ℓ ∅ b) n) :
    ∃! x : Ext X (constantSheaf F ℓ ∅ b) n, c.IsMultiple (character S) 1
      (w - extMap ℤ_[ℓ] (inverseImage (isSmooth_projection S) ℤ_[ℓ]) e
        (constantIso F (isSmooth_projection S) ℓ b) n x) := by
  have π : (projection S).IsSmooth := isSmooth_projection S
  have σ := isPuncture_splitting_one S
  have ι := isAffineBundle_projection_comp_splitting (1 : Character S)
  let t := (inverseImage σ.isSmooth ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b) n
  obtain ⟨E, hE⟩ := exists_mapExactFunctor_extMap (R := ℤ_[ℓ])
    (inverseImage_comp (F := F) π σ.isSmooth ι.isSmooth ℤ_[ℓ] rfl) e (constantIso F π ℓ b) n
  have key (x) : c.IsMultiple (character S) 1
      (w - extMap ℤ_[ℓ] (inverseImage π ℤ_[ℓ]) e (constantIso F π ℓ b) n x) ↔
        x.mapExactFunctor (inverseImage ι.isSmooth ℤ_[ℓ]) = E.symm (t w) := by
    refine (σ.isMultiple_one_iff c _).trans (Iff.trans (Eq.congr_left (map_sub t _ _)) ?_)
    rw [sub_eq_zero, AddEquiv.eq_symm_apply, eq_comm]
    exact Eq.congr_left (hE x)
  exact (existsUnique_congr key).2
    ((bijective_mapExtAddHom_constantSheaf ι X ∅ b n).existsUnique (E.symm (t w)))

/-- An inverse image times a power of the Chern class of the new character. -/
def powTerm (i : ℕ) (x : 2 * i ≤ n → Ext X (constantSheaf F ℓ ∅ (b - i)) (n - 2 * i)) :
    Ext P (constantSheaf F ℓ ∅ b) n :=
  if h : 2 * i ≤ n then
    (extMap ℤ_[ℓ] (inverseImage (isSmooth_projection S) ℤ_[ℓ]) e
      (constantIso F (isSmooth_projection S) ℓ (b - i)) (n - 2 * i) (x h)).comp
        (c.pow (character S) i (Int.sub_add_cancel b i)) (Nat.sub_add_cancel h)
  else 0

omit [IsAlgClosed F] in
theorem isMultiple_powTerm (i : ℕ)
    (x : 2 * i ≤ n → Ext X (constantSheaf F ℓ ∅ (b - i)) (n - 2 * i)) :
    c.IsMultiple (character S) i (powTerm c e i x) := by
  rw [powTerm]
  split_ifs with h
  exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]

theorem existsUnique_isMultiple_sub_powTerm {i : ℕ} {z : Ext P (constantSheaf F ℓ ∅ b) n}
    (hz : c.IsMultiple (character S) i z) :
    ∃! x, c.IsMultiple (character S) (i + 1) (z - powTerm c e i x) := by
  by_cases h : 2 * i ≤ n
  · obtain ⟨w, rfl⟩ : ∃ w : Ext P (constantSheaf F ℓ ∅ (b - i)) (n - 2 * i),
        w.comp (c.pow (character S) i (Int.sub_add_cancel b i)) (Nat.sub_add_cancel h) = z := by
      obtain rfl | ⟨a, m, ha, hm, w, rfl⟩ := hz
      · exact ⟨0, Ext.zero_comp ..⟩
      · obtain rfl : a = b - i := by lia
        obtain rfl : m = n - 2 * i := by lia
        exact ⟨w, rfl⟩
    have key (x) : c.IsMultiple (character S) (i + 1)
        (w.comp (c.pow (character S) i (Int.sub_add_cancel b i)) (Nat.sub_add_cancel h) -
          powTerm c e i x) ↔ c.IsMultiple (character S) 1
            (w - extMap ℤ_[ℓ] (inverseImage (isSmooth_projection S) ℤ_[ℓ]) e
              (constantIso F (isSmooth_projection S) ℓ (b - i)) (n - 2 * i) (x h)) := by
      rw [← isMultiple_succ_iff c e (Int.sub_add_cancel b i) (Nat.sub_add_cancel h), powTerm,
        dif_pos h, ext_sub_comp]
    obtain ⟨x, hx, huniq⟩ := existsUnique_isMultiple_sub c e w
    exact ⟨fun _ ↦ x, (key _).2 hx, fun x' hx' ↦ funext fun h' ↦ huniq _ ((key x').1 hx')⟩
  · refine ⟨fun h' ↦ (h h').elim, .inl ?_, fun x _ ↦ funext fun h' ↦ (h h').elim⟩
    obtain rfl | ⟨a, m, ha, hm, w, rfl⟩ := hz
    · rw [powTerm, dif_neg h, sub_self]
    · omega

/-- **Division with remainder** by a power of the Chern class of the new character. -/
theorem existsUnique_pow (a : ℕ) (z : Ext P (constantSheaf F ℓ ∅ b) n) :
    ∃! x : ∀ i : Fin a, 2 * (i : ℕ) ≤ n →
        Ext X (constantSheaf F ℓ ∅ (b - (i : ℕ))) (n - 2 * (i : ℕ)),
      c.IsMultiple (character S) a (z - ∑ i : Fin a, powTerm c e i (x i)) := by
  induction a with
  | zero =>
    exact ⟨fun i ↦ i.elim0, .inr ⟨b, n, add_zero b, add_zero n, _, c.comp_pow_zero _ _⟩,
      fun _ _ ↦ funext fun i ↦ i.elim0⟩
  | succ a ih =>
    obtain ⟨x₀, hx₀, h₀⟩ := ih
    obtain ⟨x₁, hx₁, h₁⟩ := existsUnique_isMultiple_sub_powTerm c e hx₀
    refine ⟨Fin.lastCases x₁ x₀, ?_, fun x hx ↦ ?_⟩
    · simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
      rwa [← sub_sub]
    · simp only [Fin.sum_univ_castSucc, ← sub_sub] at hx
      obtain rfl : (fun i : Fin a ↦ x i.castSucc) = x₀ := h₀ _ <| by
        have h : c.IsMultiple (character S) a (powTerm c e (Fin.last a : ℕ) (x (Fin.last a))) :=
          isMultiple_powTerm c e _ _
        have := hx.of_succ.add h
        rwa [sub_add_cancel] at this
      refine funext fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last, ← h₁ _ hx]
      | cast i => rw [Fin.lastCases_castSucc]

end gerbe

end WebsterWilliamson.QuotientStack
