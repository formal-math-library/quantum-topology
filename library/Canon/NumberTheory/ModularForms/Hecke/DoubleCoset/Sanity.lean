import Canon.NumberTheory.ModularForms.Hecke.DoubleCoset
import Canon.NumberTheory.ModularForms.Hecke.Basic

open scoped MatrixGroups ModularForm HeckeCosetModule UpperHalfPlane Pointwise
open HeckeCoset

noncomputable section

namespace HeckeDoubleCosetSanity

section Group

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

/-- Membership in the double coset of `D`. -/
theorem mem_carrier {D : HeckeCoset Δ H H} {g : G} :
    g ∈ D.carrier ↔ ∃ δ : Δ, mk H H δ = D ∧ (δ : G) = g :=
  Iff.rfl

/-- `HaH = HbH` iff `b = xay` with `x, y ∈ H`. -/
theorem mk_eq_mk_iff {a b : Δ} :
    mk H H a = mk H H b ↔ ∃ x ∈ H, ∃ y ∈ H, (b : G) = x * a * y :=
  Quotient.eq.trans DoubleCoset.rel_iff

/-- The chosen representative of the right coset `Hg` is `hg` with `h ∈ H`. -/
theorem out_mk (g : G) :
    ∃ h ∈ H, Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g) = h * g := by
  have e := QuotientGroup.rightRel_apply.1
    (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) g)))
  exact ⟨(g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹)⁻¹, H.inv_mem e,
    by group⟩

/-- For the trivial group the representative of `{g}` is `g`. -/
theorem out_mk_bot (g : G) :
    Quotient.out (Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup G)) g) = g := by
  obtain ⟨h, hh, e⟩ := out_mk (H := ⊥) g
  rw [e, Subgroup.mem_bot.1 hh, one_mul]

/-- For the trivial group, `[a] = [b]` iff `a = b`. -/
theorem mk_bot_eq_iff {a b : Δ} : mk ⊥ ⊥ a = mk ⊥ ⊥ b ↔ (a : G) = b := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    rw [Subgroup.mem_bot] at hx hy
    simp [e, hx, hy]
  · intro e
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by rw [← e]; group⟩

/-- For the trivial group the double coset of `a` is `{a}`. -/
theorem mem_carrier_bot {a : Δ} {g : G} : g ∈ (mk ⊥ ⊥ a).carrier ↔ g = a := by
  rw [mem_carrier]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact mk_bot_eq_iff.1 hδ
  · rintro rfl
    exact ⟨a, rfl, rfl⟩

/-- Every element of the identity double coset lies in `H`. -/
theorem mem_of_mem_carrier_one {g : G} (hg : g ∈ (1 : HeckeCoset Δ H H).carrier) : g ∈ H := by
  obtain ⟨δ, hδ, rfl⟩ := hg
  obtain ⟨x, hx, y, hy, e⟩ := mk_eq_mk_iff.1 hδ
  have e' : (1 : G) = x * δ * y := e
  have : (δ : G) = x⁻¹ * y⁻¹ := by
    calc (δ : G) = x⁻¹ * (x * δ * y) * y⁻¹ := by group
      _ = x⁻¹ * y⁻¹ := by rw [← e']; group
  rw [this]
  exact H.mul_mem (H.inv_mem hx) (H.inv_mem hy)

/-- Degenerate case: the identity double coset `Γ · 1 · Γ` is `Γ` itself (when `Γ ⊆ Δ`). -/
theorem carrier_one (hH : H.toSubmonoid ≤ Δ) : (1 : HeckeCoset Δ H H).carrier = H := by
  ext g
  refine ⟨mem_of_mem_carrier_one, fun hg => ?_⟩
  refine ⟨⟨g, hH hg⟩, ?_, rfl⟩
  rw [HeckeCoset.one_def]
  exact mk_eq_mk_iff.2 ⟨g⁻¹, H.inv_mem hg, 1, H.one_mem, by simp⟩

/-- A double coset `HzH` with `z` commuting with `H` is the single right coset `Hz`. -/
theorem rightCosets_mk_of_commute (z : Δ) (hz : ∀ h ∈ H, (z : G) * h = h * z) :
    (mk H H z).rightCosets = {Quotient.mk _ (z : G)} := by
  ext c
  simp only [rightCosets, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, ⟨δ, hδ, rfl⟩, rfl⟩
    have hδ : mk H H δ = mk H H z := hδ
    obtain ⟨x, hx, y, hy, e⟩ := mk_eq_mk_iff.1 hδ
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    have hδ' : (δ : G) = x⁻¹ * z * y⁻¹ := by rw [e]; group
    rw [hδ', show (z : G) * (x⁻¹ * z * y⁻¹)⁻¹ = z * y * (z : G)⁻¹ * x by group, hz y hy,
      show y * (z : G) * (z : G)⁻¹ * x = y * x by group]
    exact H.mul_mem hy hx
  · rintro rfl
    exact ⟨z, ⟨z, rfl, rfl⟩, rfl⟩

/-- The product of two basis elements is `HeckeCoset.mul`. -/
theorem mul_doubleCoset (a b : Δ) :
    HeckeRing.doubleCosetMul (HeckeRing.doubleCoset H a) (HeckeRing.doubleCoset H b) =
      HeckeCoset.mul (mk H H a) (mk H H b) := by
  unfold HeckeRing.doubleCosetMul HeckeRing.doubleCoset
  erw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]

open Classical in
/-- `c(Γ, D; D₃) = 1` if `D₃ = D` and `0` otherwise. -/
theorem structureConst_one_left (D D₃ : HeckeCoset Δ H H) :
    structureConst 1 D D₃ = if D₃ = D then 1 else 0 := by
  unfold structureConst
  have hδ := Quotient.out_eq D₃
  generalize (Quotient.out D₃ : Δ) = δ at hδ ⊢
  have hδ' : mk H H δ = D₃ := hδ
  subst hδ'
  have key : ∀ b ∈ D.carrier, (δ : G) * b⁻¹ ∈ (1 : HeckeCoset Δ H H).carrier →
      mk H H δ = D ∧ Quotient.mk (QuotientGroup.rightRel H) b = Quotient.mk _ (δ : G) := by
    rintro b ⟨β, hβ, rfl⟩ hb
    have hh := mem_of_mem_carrier_one hb
    refine ⟨?_, Quotient.sound (QuotientGroup.rightRel_apply.2 hh)⟩
    rw [← hβ]
    exact mk_eq_mk_iff.2 ⟨((δ : G) * (β : G)⁻¹)⁻¹, H.inv_mem hh, 1, H.one_mem, by group⟩
  split_ifs with h
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Quotient.mk _ (δ : G), δ, ⟨⟨δ, h, rfl⟩, ⟨1, rfl, by simp⟩⟩, rfl⟩, ?_⟩
    rintro ⟨c, b, ⟨hb, hb1⟩, rfl⟩
    exact Subtype.ext (key b hb hb1).2
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, b, ⟨hb, hb1⟩, rfl⟩
    exact h (key b hb hb1).1

/-- Left unit law: `[Γ]·[α] = [α]`. -/
theorem one_mul_doubleCoset (α : Δ) :
    HeckeRing.doubleCosetMul (HeckeRing.doubleCoset H 1) (HeckeRing.doubleCoset H α) =
      HeckeRing.doubleCoset H α := by
  rw [mul_doubleCoset]
  unfold HeckeCoset.mul HeckeRing.doubleCoset
  congr 1
  rw [finsum_eq_single _ (mk H H α)]
  · rw [show mk H H (1 : Δ) = 1 from rfl, structureConst_one_left, if_pos rfl]
    simp
  · intro D₃ h
    rw [show mk H H (1 : Δ) = 1 from rfl, structureConst_one_left, if_neg h]
    simp

open Classical in
/-- For the trivial group, `c([a], [b]; [d]) = 1` iff `d = ab`. -/
theorem structureConst_bot (a b d : Δ) :
    structureConst (mk ⊥ ⊥ a) (mk ⊥ ⊥ b) (mk ⊥ ⊥ d) = if (d : G) = a * b then 1 else 0 := by
  have hout : ((Quotient.out (mk ⊥ ⊥ d) : Δ) : G) = d :=
    mk_bot_eq_iff.1 (Quotient.out_eq (mk ⊥ ⊥ d))
  unfold structureConst
  rw [hout]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Quotient.mk _ (b : G), b, ⟨mem_carrier_bot.2 rfl,
      mem_carrier_bot.2 (by rw [h]; group)⟩, rfl⟩, ?_⟩
    rintro ⟨c, g, ⟨hg, -⟩, rfl⟩
    exact Subtype.ext (congrArg (Quotient.mk (QuotientGroup.rightRel ⊥)) (mem_carrier_bot.1 hg))
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, g, ⟨hg, hg'⟩, rfl⟩
    rw [mem_carrier_bot.1 hg] at hg'
    exact h (by rw [← mem_carrier_bot.1 hg']; group)

/-- For the trivial group, `H(1, Δ)` is the monoid ring: `[a]·[b] = [ab]` (in this order). -/
theorem mul_doubleCoset_bot (a b : Δ) :
    HeckeRing.doubleCosetMul (HeckeRing.doubleCoset ⊥ a) (HeckeRing.doubleCoset ⊥ b) =
      HeckeRing.doubleCoset ⊥ (a * b) := by
  rw [mul_doubleCoset]
  unfold HeckeCoset.mul HeckeRing.doubleCoset
  congr 1
  rw [finsum_eq_single _ (mk ⊥ ⊥ (a * b))]
  · rw [structureConst_bot, if_pos (show ((a * b : Δ) : G) = a * b from rfl)]
    simp
  · intro D₃ h
    obtain ⟨d, rfl⟩ : ∃ d, mk ⊥ ⊥ d = D₃ := Quotient.exists_rep D₃
    rw [structureConst_bot, if_neg, Nat.cast_zero, Finsupp.single_zero]
    intro e
    exact h (mk_bot_eq_iff.2 (by simp [e]))

/-- `[a] = [b]` in `H(Γ, Δ)` iff `b ∈ ΓaΓ`. -/
theorem doubleCoset_eq_iff {a b : Δ} :
    HeckeRing.doubleCoset H a = HeckeRing.doubleCoset H b ↔
      ∃ x ∈ H, ∃ y ∈ H, (b : G) = x * a * y := by
  rw [← mk_eq_mk_iff]
  unfold HeckeRing.doubleCoset
  exact HeckeCosetModule.of.injective.eq_iff.trans (Finsupp.single_left_inj one_ne_zero)

/-- `[α] ≠ 0` in `H(Γ, Δ)`. -/
theorem doubleCoset_ne_zero (α : Δ) : HeckeRing.doubleCoset H α ≠ 0 := by
  intro h
  have h' : Finsupp.single (mk H H α) (1 : ℤ) = 0 := congrArg HeckeCosetModule.of.symm h
  exact one_ne_zero (Finsupp.single_eq_zero.1 h')

end Group

/-- `H = ⟨(0 1)⟩ ≤ S₃`, the stabiliser of `2`. -/
abbrev stabTwo : Subgroup (Equiv.Perm (Fin 3)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)

/-- Membership in `⟨(0 1)⟩`: fixing `2`. -/
theorem mem_stabTwo {g : Equiv.Perm (Fin 3)} : g ∈ stabTwo ↔ g 2 = 2 :=
  MulAction.mem_stabilizer_iff

/-- `(0 2) ∈ Δ = S₃`. -/
def swapZeroTwo : (⊤ : Submonoid (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 0 2, trivial⟩

/-- `H(0 2)H = S₃ ∖ H`. -/
theorem mem_carrier_swapZeroTwo {g : Equiv.Perm (Fin 3)} :
    g ∈ (mk stabTwo stabTwo swapZeroTwo).carrier ↔ g 2 ≠ 2 := by
  rw [mem_carrier]
  constructor
  · rintro ⟨δ, hδ, rfl⟩ h2
    obtain ⟨x, hx, y, hy, e⟩ := mk_eq_mk_iff.1 hδ
    rw [mem_stabTwo] at hx hy
    have e2 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 2) e
    simp only [swapZeroTwo, Equiv.Perm.mul_apply, hy, h2, hx, Equiv.swap_apply_right] at e2
    exact absurd e2 (by decide)
  · intro h
    refine ⟨⟨g, trivial⟩, mk_eq_mk_iff.2 ⟨Equiv.swap (g 2) 0, ?_,
      (Equiv.swap (g 2) 0 * g)⁻¹ * Equiv.swap 0 2, ?_,
      show Equiv.swap 0 2 = _ * g * _ by group⟩, rfl⟩
    · rw [mem_stabTwo]
      exact Equiv.swap_apply_of_ne_of_ne h.symm (by decide)
    · rw [mem_stabTwo, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.inv_eq_iff_eq,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Multiplicity: `c(D, D; [H]) = 2` for `H = ⟨(0 1)⟩ ≤ S₃`, `D = H(0 2)H`, `Δ = S₃`. -/
theorem structureConst_swapZeroTwo :
    structureConst (mk stabTwo stabTwo swapZeroTwo) (mk stabTwo stabTwo swapZeroTwo) 1 = 2 := by
  unfold structureConst
  have hδ :=
    Quotient.out_eq (1 : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) stabTwo stabTwo)
  generalize (Quotient.out (1 : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) stabTwo stabTwo) :
    (⊤ : Submonoid (Equiv.Perm (Fin 3)))) = δ at hδ ⊢
  have hδ2 : (δ : Equiv.Perm (Fin 3)) 2 = 2 :=
    mem_stabTwo.1 (mem_of_mem_carrier_one ⟨δ, hδ, rfl⟩)
  have hS : {b ∈ (mk stabTwo stabTwo swapZeroTwo).carrier |
      (δ : Equiv.Perm (Fin 3)) * b⁻¹ ∈ (mk stabTwo stabTwo swapZeroTwo).carrier} =
        {b | b 2 ≠ 2} := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_carrier_swapZeroTwo, Equiv.Perm.mul_apply]
    constructor
    · exact And.left
    · intro hb
      refine ⟨hb, fun h => hb ?_⟩
      rw [← hδ2] at h
      have h' := (Equiv.injective _ h)
      rw [Equiv.Perm.inv_eq_iff_eq] at h'
      exact h'.symm.trans hδ2
  have hI : Quotient.mk (QuotientGroup.rightRel stabTwo) '' {b | b 2 ≠ 2} =
      {Quotient.mk _ (Equiv.swap 0 2), Quotient.mk _ (Equiv.swap 1 2)} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hj : b⁻¹ 2 ≠ 2 := fun h => hb (by rw [Equiv.Perm.inv_eq_iff_eq] at h; exact h.symm)
      have key : ∀ j : Fin 3, b⁻¹ 2 = j → Quotient.mk (QuotientGroup.rightRel stabTwo) b =
          Quotient.mk _ (Equiv.swap j 2) := by
        intro j hj'
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 (mem_stabTwo.2 ?_))
        rw [Equiv.Perm.mul_apply, hj', Equiv.swap_apply_left]
      generalize e : b⁻¹ 2 = j at hj
      fin_cases j
      · exact Or.inl (key 0 e)
      · exact Or.inr (key 1 e)
      · exact absurd rfl hj
    · rintro (rfl | rfl)
      · exact ⟨_, by decide, rfl⟩
      · exact ⟨_, by decide, rfl⟩
  have hne : (Quotient.mk (QuotientGroup.rightRel stabTwo) (Equiv.swap (0 : Fin 3) 2)) ≠
      Quotient.mk _ (Equiv.swap 1 2) := by
    intro h
    have h' := mem_stabTwo.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact h))
    exact absurd h' (by decide)
  rw [hS, hI, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- The graph `X ← X → Z` of a finite-to-one map `φ`. -/
def graphCorrespondence {X Z : Type} (φ : X → Z) (hφ : ∀ z, (φ ⁻¹' {z}).Finite) :
    Function.Correspondence.{0, 0, 0} X Z :=
  ⟨X, id, φ, fun x => by simp, hφ⟩

/-- The graph of `φ` is the single-valued map `x ↦ [φ x]`. -/
theorem image_graphCorrespondence {X Z : Type} (φ : X → Z) (hφ : ∀ z, (φ ⁻¹' {z}).Finite)
    (x : X) : (graphCorrespondence φ hφ).image x = Finsupp.single (φ x) 1 := by
  show ∑ᶠ y ∈ id ⁻¹' {x}, Finsupp.single (φ y) 1 = _
  rw [Set.preimage_id, finsum_mem_singleton]

/-- The correspondence `pt ← Bool → pt`. -/
def twoPoint : Function.Correspondence.{0, 0, 0} Unit Unit :=
  ⟨Bool, fun _ => (), fun _ => (), fun _ => by simp, fun _ => by simp⟩

/-- Multiplicity: `pt ← Bool → pt` sends the point to twice the point. -/
theorem image_twoPoint : twoPoint.image () = Finsupp.single () 2 := by
  rw [Function.Correspondence.image,
    show twoPoint.left ⁻¹' {()} = Set.univ from Set.eq_univ_of_forall fun _ => rfl,
    finsum_mem_univ]
  show (∑ᶠ _ : Bool, Finsupp.single () 1) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, ← Finsupp.single_add]

/-- Finite-to-one: a correspondence on `pt × pt` has a finite middle set. -/
theorem finite_Y_unit (T : Function.Correspondence.{0, 0, 0} Unit Unit) : Finite T.Y := by
  have h := T.finite_left ()
  rw [show T.left ⁻¹' {()} = Set.univ from Set.eq_univ_of_forall fun _ => rfl] at h
  exact Set.finite_univ_iff.1 h

/-- The graph `ℤ ← ℤ → ℕ` of `n ↦ |n|`: Milne's simplest example of a correspondence (Remark 5.31,
`Y` the graph of a map `φ : X → Z`, `Y → X` a bijection); `n ↦ |n|` is two-to-one away from `0`,
so every fibre `{m, -m}` is finite. -/
def natAbsGraph : Function.Correspondence.{0, 0, 0} ℤ ℕ where
  Y := ℤ
  left := id
  right := Int.natAbs
  finite_left x := by simp
  finite_right m := (Set.toFinite {(m : ℤ), -(m : ℤ)}).subset fun n hn => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The graph of `n ↦ |n|` sends `-3` to the single point `3`. -/
theorem image_natAbsGraph : natAbsGraph.image (-3) = Finsupp.single 3 1 := by
  show ∑ᶠ y ∈ id ⁻¹' {(-3 : ℤ)}, Finsupp.single (Int.natAbs y) 1 = _
  rw [Set.preimage_id, finsum_mem_singleton]
  rfl

section UpperHalfPlane

variable {Δ : Submonoid (GL (Fin 2) ℝ)}

/-- For the trivial group, the correspondence of `[α]` is the map `z ↦ αz`. -/
theorem correspondence_bot (α : Δ) (z : ℍ) :
    (mk ⊥ ⊥ α).correspondence z = Finsupp.single (Quotient.mk'' ((α : GL (Fin 2) ℝ) • z)) 1 := by
  rw [correspondence, rightCosets_mk_of_commute α (by simp), finsum_mem_singleton, out_mk_bot]

/-- The correspondence of `[Γ]` is the identity `Γz ↦ Γz`. -/
theorem correspondence_one {Γ : Subgroup (GL (Fin 2) ℝ)} (z : ℍ) :
    (1 : HeckeCoset Δ Γ Γ).correspondence z = Finsupp.single (Quotient.mk'' z) 1 := by
  rw [correspondence, HeckeCoset.one_def, rightCosets_mk_of_commute _ (by simp),
    finsum_mem_singleton]
  obtain ⟨h, hh, e⟩ := out_mk (H := Γ) (((⟨1, Δ.one_mem⟩ : Δ)) : GL (Fin 2) ℝ)
  rw [e]
  congr 1
  exact Quotient.sound' ⟨⟨h, hh⟩, by simp⟩

/-- For the trivial group, pullback-and-trace of `f` along `[α]` is `z ↦ f(αz)`. -/
theorem trace_bot (α : Δ) (f : MulAction.orbitRel.Quotient (⊥ : Subgroup (GL (Fin 2) ℝ)) ℍ → ℂ)
    (z : ℍ) : (mk ⊥ ⊥ α).trace f z = f (Quotient.mk'' ((α : GL (Fin 2) ℝ) • z)) := by
  rw [trace, correspondence_bot, Finsupp.sum_single_index (by simp)]
  simp

/-- Pullback-and-trace along `[Γ]` is the identity. -/
theorem trace_one {Γ : Subgroup (GL (Fin 2) ℝ)} (f : MulAction.orbitRel.Quotient Γ ℍ → ℂ)
    (z : ℍ) : (1 : HeckeCoset Δ Γ Γ).trace f z = f (Quotient.mk'' z) := by
  rw [trace, correspondence_one, Finsupp.sum_single_index (by simp)]
  simp

/-- `Γ`-invariance: `Σᵢ [Γαᵢz]` depends only on `Γz`; the right cosets `Γαᵢ` are permuted by
`Γαᵢ ↦ Γαᵢγ`, so a single-coset correspondence fails this. -/
theorem correspondence_smul {Γ : Subgroup (GL (Fin 2) ℝ)} (hΓ : Γ.toSubmonoid ≤ Δ)
    (D : HeckeCoset Δ Γ Γ) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ) (z : ℍ) :
    D.correspondence (γ • z) = D.correspondence z := by
  have hcl : ∀ x ∈ D.carrier, ∀ h ∈ Γ, ∀ k ∈ Γ, h * x * k ∈ D.carrier := by
    rintro _ ⟨δ, hδ, rfl⟩ h hh k hk
    refine ⟨⟨_, Δ.mul_mem (Δ.mul_mem (hΓ hh) δ.2) (hΓ hk)⟩, ?_, rfl⟩
    rw [← hδ]
    exact (mk_eq_mk_iff.2 ⟨h, hh, k, hk, rfl⟩).symm
  have hmem : ∀ c, c ∈ D.rightCosets ↔ Quotient.out c ∈ D.carrier := by
    intro c
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h, hh, he⟩ := out_mk (H := Γ) x
      rw [he, ← mul_one (h * x)]
      exact hcl x hx h hh 1 Γ.one_mem
    · intro hc
      exact ⟨Quotient.out c, hc, Quotient.out_eq c⟩
  have hsmul : ∀ x h : GL (Fin 2) ℝ, h ∈ Γ →
      (Quotient.mk'' ((h * x) • z) : MulAction.orbitRel.Quotient Γ ℍ) = Quotient.mk'' (x • z) :=
    fun x h hh => Quotient.sound' ⟨⟨h, hh⟩, (mul_smul h x z).symm⟩
  unfold correspondence
  refine finsum_mem_eq_of_bijOn
    (fun c => Quotient.mk (QuotientGroup.rightRel Γ) (Quotient.out c * γ)) ⟨?_, ?_, ?_⟩ ?_
  · intro c hc
    rw [hmem] at hc ⊢
    obtain ⟨h, hh, he⟩ := out_mk (H := Γ) (Quotient.out c * γ)
    rw [he, ← mul_assoc]
    exact hcl _ hc h hh γ hγ
  · intro c₁ _ c₂ _ he
    have h12 := QuotientGroup.rightRel_apply.1 (Quotient.exact he)
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    convert h12 using 1
    group
  · intro c' hc'
    obtain ⟨h, hh, he⟩ := out_mk (H := Γ) (Quotient.out c' * γ⁻¹)
    refine ⟨Quotient.mk _ (Quotient.out c' * γ⁻¹), ?_, ?_⟩
    · rw [hmem] at hc' ⊢
      rw [he, ← mul_assoc]
      exact hcl _ hc' h hh _ (Γ.inv_mem hγ)
    · dsimp only
      rw [he]
      conv_rhs => rw [← Quotient.out_eq c']
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      convert Γ.inv_mem hh using 1
      group
  · intro c _
    obtain ⟨h, hh, he⟩ := out_mk (H := Γ) (Quotient.out c * γ)
    rw [he, hsmul _ h hh, mul_smul]

/-- `Γ`-invariance of pullback-and-trace: `z ↦ Σᵢ f(Γαᵢz)` is a function on `Γ\ℍ`. -/
theorem trace_smul {Γ : Subgroup (GL (Fin 2) ℝ)} (hΓ : Γ.toSubmonoid ≤ Δ) (D : HeckeCoset Δ Γ Γ)
    (f : MulAction.orbitRel.Quotient Γ ℍ → ℂ) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ) (z : ℍ) :
    D.trace f (γ • z) = D.trace f z := by
  rw [trace, trace, correspondence_smul hΓ D hγ]

/-- The trivial group and any `Δ` form a Hecke triple. -/
instance isHeckeTriple_bot : IsHeckeTriple Δ (⊥ : Subgroup (GL (Fin 2) ℝ)) ⊥ :=
  IsHeckeTriple.of_diagonal (fun x hx => by rw [Subgroup.mem_bot.1 hx]; exact Δ.one_mem)
    fun g _ => by
      show Subgroup.Commensurable (ConjAct.toConjAct g • (⊥ : Subgroup (GL (Fin 2) ℝ))) ⊥
      rw [Subgroup.smul_bot]

/-- A correspondence whose fibre over `x` is the single point `y₀` sends `x` to `[right y₀]`. -/
theorem image_eq_single_of {X Z : Type} (T : Function.Correspondence.{0, 0, 0} X Z) (x : X)
    (y₀ : T.Y) (h : ∀ y, T.left y = x ↔ y = y₀) : T.image x = Finsupp.single (T.right y₀) 1 := by
  rw [Function.Correspondence.image, show T.left ⁻¹' {x} = {y₀} from Set.ext h,
    finsum_mem_singleton]

/-- For the trivial group the Hecke correspondence of `α` is the graph of `z ↦ αz`. -/
theorem image_hecke_bot (α : Δ) (z : ℍ) :
    (Function.Correspondence.hecke ⊥ α).image (Quotient.mk'' z) =
      Finsupp.single (Quotient.mk'' ((α : GL (Fin 2) ℝ) • z)) 1 := by
  refine image_eq_single_of (Function.Correspondence.hecke ⊥ α) _ (Quotient.mk'' z)
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · induction y using Quotient.inductionOn with | h w => ?_
    obtain ⟨g, hg⟩ := Quotient.exact hy
    have hw : z = w := by
      dsimp only [id] at hg
      rw [← hg, Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul]
    refine Quotient.sound' ⟨1, ?_⟩
    dsimp only
    rw [one_smul, hw]
  · rw [hy]
    rfl

/-- `S = (0 -1; 1 0) ∈ GL(2, ℝ)`, of order `4`, with `S² = -1` acting trivially on `ℍ`. -/
def matS : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by norm_num [Matrix.det_fin_two])

/-- `diag(2, 1) ∈ GL(2, ℝ)`. -/
def diagTwoOne : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [Matrix.det_fin_two])

/-- `S² = -1`. -/
theorem matS_mul_matS : matS * matS = -1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [matS, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S⁻¹ = -S`. -/
theorem matS_inv : matS⁻¹ = -matS :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, matS_mul_matS, neg_neg])

/-- `⟨S⟩ = {1, -1, S, -S}`. -/
theorem mem_zpowers_matS {g : GL (Fin 2) ℝ} (hg : g ∈ Subgroup.zpowers matS) :
    g = 1 ∨ g = -1 ∨ g = matS ∨ g = -matS := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  clear hg
  induction n using Int.induction_on with
  | zero => exact Or.inl (zpow_zero _)
  | succ n ih =>
    rw [zpow_add_one]
    rcases ih with h | h | h | h <;> rw [h] <;> simp [matS_mul_matS]
  | pred n ih =>
    rw [zpow_sub_one, matS_inv]
    rcases ih with h | h | h | h <;> rw [h] <;> simp [matS_mul_matS]

/-- `⟨S⟩` is finite. -/
instance finite_zpowers_matS : Finite (Subgroup.zpowers matS) :=
  ((Set.toFinite {1, -1, matS, -matS}).subset fun _ hg => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using mem_zpowers_matS hg).to_subtype

/-- Two finite subgroups are commensurable. -/
theorem commensurable_of_finite {G : Type*} [Group G] {H K : Subgroup G} [Finite H]
    [Finite K] : H.Commensurable K :=
  ⟨Subgroup.index_ne_zero_of_finite, Subgroup.index_ne_zero_of_finite⟩

/-- `(⟨S⟩, GL(2, ℝ))` is a Hecke pair: every conjugate of the finite group `⟨S⟩` is finite. -/
instance isHeckeTriple_zpowers_matS :
    IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℝ)) (Subgroup.zpowers matS)
      (Subgroup.zpowers matS) :=
  IsHeckeTriple.of_diagonal (fun _ _ => trivial) fun g _ => by
    show Subgroup.Commensurable (ConjAct.toConjAct g • Subgroup.zpowers matS) _
    have : Finite (ConjAct.toConjAct g • Subgroup.zpowers matS : Subgroup _) :=
      Finite.of_equiv _ (Subgroup.equivSMul (ConjAct.toConjAct g) _).toEquiv
    exact commensurable_of_finite

/-- `Sz = -1/z`. -/
theorem coe_matS_smul (z : ℍ) : ((matS • z : ℍ) : ℂ) = -1 / z := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by
    simp [matS, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two])]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, matS,
    Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- `i` is the only fixed point of `S` in `ℍ`. -/
theorem eq_I_of_matS_smul {z : ℍ} (h : matS • z = z) : z = UpperHalfPlane.I := by
  have h1 := congrArg ((↑) : ℍ → ℂ) h
  rw [coe_matS_smul, div_eq_iff z.ne_zero] at h1
  have h2 : ((z : ℂ) - Complex.I) * ((z : ℂ) + Complex.I) = 0 := by
    linear_combination -h1 - Complex.I_sq
  have h3 : (z : ℂ) + Complex.I ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [z.im_pos, UpperHalfPlane.coe_im z]
  exact UpperHalfPlane.ext (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3))

/-- `⟨S⟩ ∩ α⁻¹⟨S⟩α = {±1}` for `α = diag(2, 1)`: `α(±S)α⁻¹` has `(0, 1)` entry `∓2`. -/
theorem eq_one_or_neg_one {g : GL (Fin 2) ℝ} (hg : g ∈ Subgroup.zpowers matS)
    (h : diagTwoOne * g * diagTwoOne⁻¹ ∈ Subgroup.zpowers matS) : g = 1 ∨ g = -1 := by
  have key : ∀ g', g' = matS ∨ g' = -matS → diagTwoOne * g' * diagTwoOne⁻¹ ∉
      Subgroup.zpowers matS := by
    intro g' hg' hh
    have e := congrArg (fun x : GL (Fin 2) ℝ => (x : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
      (inv_mul_cancel_right (diagTwoOne * g') diagTwoOne)
    rcases mem_zpowers_matS hh with h' | h' | h' | h' <;> rcases hg' with rfl | rfl <;>
      rw [h'] at e <;>
      norm_num [matS, diagTwoOne, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply,
        Fin.sum_univ_two] at e
  rcases mem_zpowers_matS hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (key _ (Or.inl rfl))
  · exact absurd h (key _ (Or.inr rfl))

/-- Test, a fibre with two points: for `Γ = ⟨S⟩`, `Δ = GL(2, ℝ)` and `α = diag(2, 1)`,
`Γ ∩ α⁻¹Γα = {±1}`, so over `Γz` (`z ≠ i`) the Hecke correspondence has the two points
`Γ'z ≠ Γ'Sz`, and `Γz ↦ [Γαz] + [ΓαSz]`. -/
theorem image_hecke_zpowers (z : ℍ) (hz : z ≠ UpperHalfPlane.I) :
    (Function.Correspondence.hecke (Subgroup.zpowers matS)
        (⟨diagTwoOne, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin 2) ℝ)))).image
        (Quotient.mk'' z) =
      Finsupp.single (Quotient.mk'' (diagTwoOne • z)) 1 +
        Finsupp.single (Quotient.mk'' (diagTwoOne • matS • z)) 1 := by
  set T := Function.Correspondence.hecke (Subgroup.zpowers matS)
    (⟨diagTwoOne, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin 2) ℝ)))
  have hne : (Quotient.mk'' z : T.Y) ≠ Quotient.mk'' (matS • z) := by
    intro e
    obtain ⟨g, hg⟩ := Quotient.exact e
    have hm := Subgroup.mem_inf.1 g.2
    have h2 := hm.2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct] at h2
    dsimp only at hg
    rw [Subgroup.smul_def] at hg
    rcases eq_one_or_neg_one hm.1 h2 with h | h <;> rw [h] at hg
    · exact hz (eq_I_of_matS_smul (by rw [← one_smul (GL (Fin 2) ℝ) (matS • z)]; exact hg))
    · exact hz (eq_I_of_matS_smul (by
        rw [← one_smul (GL (Fin 2) ℝ) (matS • z), ← UpperHalfPlane.neg_smul]; exact hg))
  have hfib : T.left ⁻¹' {Quotient.mk'' z} =
      {(Quotient.mk'' z : T.Y), Quotient.mk'' (matS • z)} := by
    ext y
    induction y using Quotient.inductionOn with | h w => ?_
    change _ = _ ↔ _ = _ ∨ _ = _
    constructor
    · intro hy
      obtain ⟨g, hg⟩ := Quotient.exact hy
      dsimp only [id] at hg
      rw [Subgroup.smul_def] at hg
      rcases mem_zpowers_matS g.2 with h | h | h | h <;> rw [h] at hg <;> rw [← hg]
      · rw [one_smul]; exact Or.inl rfl
      · rw [UpperHalfPlane.neg_smul, one_smul]; exact Or.inl rfl
      · exact Or.inr rfl
      · rw [UpperHalfPlane.neg_smul]; exact Or.inr rfl
    · rintro (h | h) <;> rw [h]
      · rfl
      · exact Quotient.sound' ⟨⟨matS, Subgroup.mem_zpowers _⟩, rfl⟩
  rw [Function.Correspondence.image, hfib]
  exact finsum_mem_pair hne

/-- For the trivial group, `[α]·f = f ∣[k] α` (no extra `det(α)^{k-1}`). -/
theorem slashAction_bot (k : ℤ) (α : Δ) (f : ℍ → ℂ) :
    HeckeRing.slashAction k (HeckeRing.doubleCoset ⊥ α) f = f ∣[k] (α : GL (Fin 2) ℝ) := by
  rw [HeckeRing.slashAction, HeckeRing.doubleCoset, Equiv.symm_apply_apply,
    Finsupp.sum_single_index (by simp), one_smul, rightCosets_mk_of_commute α (by simp),
    finsum_mem_singleton, out_mk_bot]

end UpperHalfPlane

/-- `Γ(1) ⊆ Δ`: the pair `(Γ(1), Δ)` of Example 5.32 has `Γ(1)` inside `Δ`. -/
theorem sl_le_heckeMonoid :
    (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).toSubmonoid ≤ ModularForm.heckeMonoid := by
  intro g hg
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hg
  refine ⟨⟨γ.1, ?_⟩, ?_⟩
  · ext i j
    simp
  · rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      ← RingHom.map_det, γ.2, map_one]
    exact one_pos

/-- Non-instance: `(-1 0; 0 1)` (integral, determinant `-1`) is not in `Δ`. -/
theorem negDiag_not_mem_heckeMonoid :
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ), 0; 0, 1] (by simp) ∉
      ModularForm.heckeMonoid := by
  rintro ⟨-, h⟩
  norm_num [Matrix.det_fin_two_of] at h

/-- Degenerate case: `T(a, 0) = 0`. -/
theorem heckeDiag_zero (a : ℕ) : ModularForm.heckeDiag a 0 = 0 := by
  simp [ModularForm.heckeDiag]

/-- `T(1, 1) = [Γ(1)]`, the unit double coset. -/
theorem heckeDiag_one_one : ModularForm.heckeDiag 1 1 = HeckeRing.doubleCoset 𝒮ℒ 1 := by
  rw [ModularForm.heckeDiag, dif_neg (by norm_num)]
  congr 1
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Non-instance: for `ad ∉ {0, 1}`, `T(a, d) ≠ T(1, 1)` (the determinants differ). -/
theorem heckeDiag_ne_one {a d : ℕ} (h0 : a * d ≠ 0) (h1 : a * d ≠ 1) :
    ModularForm.heckeDiag a d ≠ HeckeRing.doubleCoset 𝒮ℒ 1 := by
  rw [ModularForm.heckeDiag, dif_neg h0]
  intro h
  obtain ⟨x, hx, y, hy, e⟩ := doubleCoset_eq_iff.1 h.symm
  have hdet := congrArg Matrix.GeneralLinearGroup.det e
  rw [map_mul, map_mul, Subgroup.HasDetOne.det_eq hx, Subgroup.HasDetOne.det_eq hy] at hdet
  have hv := congrArg Units.val hdet
  simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two_of] at hv
  exact h1 (by exact_mod_cast hv)

/-- `T(p) ≠ [Γ(1)]` for `p ≥ 2`. -/
theorem heckePrime_ne_one {p : ℕ} (hp : 2 ≤ p) :
    ModularForm.heckePrime p ≠ HeckeRing.doubleCoset 𝒮ℒ 1 :=
  heckeDiag_ne_one (by omega) (by omega)

/-- `T(n)` at a prime is `T(p) = T(1, p)` (the pair `(p, 1)` fails `a ∣ d`). -/
theorem heckeT_prime {p : ℕ} (hp : p.Prime) : ModularForm.heckeT p = ModularForm.heckePrime p := by
  have : ({x ∈ p.divisorsAntidiagonal | x.1 ∣ x.2} : Finset (ℕ × ℕ)) = {(1, p)} := by
    ext ⟨a, d⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, -⟩, had⟩
      rcases Nat.prime_mul_iff.1 hp with ⟨ha, rfl⟩ | ⟨-, rfl⟩
      · exact absurd (Nat.dvd_one.1 had ▸ ha) Nat.not_prime_one
      · simp
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨one_mul _, hp.ne_zero⟩, one_dvd _⟩
  rw [ModularForm.heckeT, this, Finset.sum_singleton, ModularForm.heckePrime]

/-- `T(1) = [Γ(1)]`. -/
theorem heckeT_one : ModularForm.heckeT 1 = HeckeRing.doubleCoset 𝒮ℒ 1 := by
  rw [ModularForm.heckeT, Nat.divisorsAntidiagonal_one, Finset.filter_singleton,
    if_pos (dvd_refl 1), Finset.sum_singleton, heckeDiag_one_one]

/-- Degenerate case: `T(0) = 0`. -/
theorem heckeT_zero : ModularForm.heckeT 0 = 0 := by
  simp [ModularForm.heckeT]

/-- Agreement on `M_k(Γ(1))`: `T(1)` acts as the level-one Hecke operator `T₁`. -/
theorem slashAction_heckeT_one (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    HeckeRing.slashAction k (ModularForm.heckeT 1) f = ModularForm.heckeOperator k 1 f := by
  rw [heckeT_one, HeckeRing.slashAction, HeckeRing.doubleCoset, Equiv.symm_apply_apply,
    Finsupp.sum_single_index (by simp), one_smul, rightCosets_mk_of_commute 1 (by simp),
    finsum_mem_singleton]
  obtain ⟨h, hh, e⟩ := out_mk (H := 𝒮ℒ) ((1 : ModularForm.heckeMonoid) : GL (Fin 2) ℝ)
  rw [e, OneMemClass.coe_one, mul_one, SlashInvariantForm.slash_action_eqn f h hh]
  have hm : ModularForm.heckeMatrix 1 1 0 = 1 := by
    rw [ModularForm.heckeMatrix, dif_neg (by norm_num)]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  simp [ModularForm.heckeOperator, hm]

/-- Test (rows convention): `(1 1; 0 1)` sends the basis `(ω₁, ω₂)` to `(ω₁ + ω₂, ω₂)`. -/
theorem glSMul_upper (L : PeriodPair) :
    (L.glSMul (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 1; 0, 1] (by simp))).ω₁ =
      L.ω₁ + L.ω₂ ∧
    (L.glSMul (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), 1; 0, 1] (by simp))).ω₂ =
      L.ω₂ := by
  simp [PeriodPair.glSMul]

/-- `Λ ↦ αΛ` is a left action: `(gh)Λ = g(hΛ)`. -/
theorem lattice_glSMul_mul (L : PeriodPair) (g h : GL (Fin 2) ℝ) :
    (L.glSMul (g * h)).lattice = ((L.glSMul h).glSMul g).lattice := by
  have h1 : (L.glSMul (g * h)).ω₁ = ((L.glSMul h).glSMul g).ω₁ := by
    simp only [PeriodPair.glSMul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    ring
  have h2 : (L.glSMul (g * h)).ω₂ = ((L.glSMul h).glSMul g).ω₂ := by
    simp only [PeriodPair.glSMul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    ring
  rw [PeriodPair.lattice, PeriodPair.lattice, h1, h2]

/-- A change of basis by `γ ∈ Γ(1)` does not change the lattice. -/
theorem lattice_glSMul_of_mem {g : GL (Fin 2) ℝ} (hg : g ∈ 𝒮ℒ) (L : PeriodPair) :
    (L.glSMul g).lattice = L.lattice := by
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hg
  have hent : ∀ i j, (((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ).1 i j : ℝ) : ℂ) =
      ((γ i j : ℤ) : ℂ) := by
    intro i j
    simp
  have hdet : ((γ 0 0 : ℤ) : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
    have : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
    exact_mod_cast this
  have hz : ∀ (S : Submodule ℤ ℂ) (n : ℤ) (x : ℂ), x ∈ S → (n : ℂ) * x ∈ S :=
    fun S n x hx => by simpa [zsmul_eq_mul] using S.smul_mem n hx
  simp only [PeriodPair.lattice, PeriodPair.glSMul, hent]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl) <;>
      exact add_mem (hz _ _ _ (Submodule.subset_span (by simp)))
        (hz _ _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    set v₁ := (γ 0 0 : ℂ) * L.ω₁ + (γ 0 1 : ℂ) * L.ω₂ with hv₁
    set v₂ := (γ 1 0 : ℂ) * L.ω₁ + (γ 1 1 : ℂ) * L.ω₂ with hv₂
    have m₁ : v₁ ∈ Submodule.span ℤ {v₁, v₂} := Submodule.subset_span (Set.mem_insert _ _)
    have m₂ : v₂ ∈ Submodule.span ℤ {v₁, v₂} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rintro _ (rfl | rfl)
    · have e : L.ω₁ = (γ 1 1 : ℂ) * v₁ + ((-γ 0 1 : ℤ) : ℂ) * v₂ := by
        rw [hv₁, hv₂]; push_cast; linear_combination (-L.ω₁) * hdet
      rw [SetLike.mem_coe, e]
      exact add_mem (hz _ _ _ m₁) (hz _ _ _ m₂)
    · have e : L.ω₂ = ((-γ 1 0 : ℤ) : ℂ) * v₁ + (γ 0 0 : ℂ) * v₂ := by
        rw [hv₁, hv₂]; push_cast; linear_combination (-L.ω₂) * hdet
      rw [SetLike.mem_coe, e]
      exact add_mem (hz _ _ _ m₁) (hz _ _ _ m₂)

section Lattice

variable {Δ : Submonoid (GL (Fin 2) ℝ)}

/-- For `z` commuting with `Γ(1)`, `[z]·Λ = zΛ`. -/
theorem latticeAction_central (z : Δ) (hz : ∀ h ∈ 𝒮ℒ, (z : GL (Fin 2) ℝ) * h = h * z)
    (Λ : Complex.FullLattice) :
    HeckeRing.latticeAction (HeckeRing.doubleCoset 𝒮ℒ z) (FreeAbelianGroup.of Λ) =
      FreeAbelianGroup.of ⟨(Λ.exists_periodPair.choose.glSMul z).lattice, _, rfl⟩ := by
  unfold HeckeRing.latticeAction HeckeRing.doubleCoset
  erw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul,
    FreeAbelianGroup.lift_apply_of]
  rw [HeckeCoset.latticeImage, rightCosets_mk_of_commute z hz, finsum_mem_singleton]
  obtain ⟨h, hh, e⟩ := out_mk (H := 𝒮ℒ) (z : GL (Fin 2) ℝ)
  congr 1
  apply Complex.FullLattice.ext
  dsimp only
  rw [e, lattice_glSMul_mul, lattice_glSMul_of_mem hh]

/-- `[Γ(1)]·Λ = Λ`. -/
theorem latticeAction_one (Λ : Complex.FullLattice) :
    HeckeRing.latticeAction (HeckeRing.doubleCoset 𝒮ℒ (1 : Δ)) (FreeAbelianGroup.of Λ) =
      FreeAbelianGroup.of Λ := by
  rw [latticeAction_central 1 (by simp)]
  congr 1
  apply Complex.FullLattice.ext
  dsimp only
  rw [OneMemClass.coe_one, lattice_glSMul_of_mem (one_mem _), Λ.exists_periodPair.choose_spec]

/-- The scalar matrix `2 = (2 0; 0 2) ∈ GL(2, ℝ)`. -/
def twoI : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp)

/-- `2` is central. -/
theorem twoI_commute (h : GL (Fin 2) ℝ) : twoI * h = h * twoI :=
  Units.ext (by simp [twoI])

/-- `[Γ(1) 2 Γ(1)]·Λ = [2Λ]` (not `[Λ/2]`). -/
theorem latticeAction_two (h2 : twoI ∈ Δ) (Λ : Complex.FullLattice) :
    HeckeRing.latticeAction (HeckeRing.doubleCoset 𝒮ℒ (⟨twoI, h2⟩ : Δ)) (FreeAbelianGroup.of Λ) =
      FreeAbelianGroup.of (Units.mk0 (2 : ℂ) two_ne_zero • Λ) := by
  rw [latticeAction_central _ (fun h _ => twoI_commute h)]
  congr 1
  apply Complex.FullLattice.ext
  show (Λ.exists_periodPair.choose.glSMul twoI).lattice =
    Units.mk0 (2 : ℂ) two_ne_zero • Λ.toSubmodule
  have hL := Λ.exists_periodPair.choose_spec
  generalize Λ.exists_periodPair.choose = L at hL ⊢
  rw [← hL]
  simp [PeriodPair.lattice, PeriodPair.glSMul, twoI, Units.smul_def, Submodule.smul_span,
    Set.smul_set_insert, Set.smul_set_singleton, Matrix.one_fin_two]

/-- `[Γ(1)]·F = F` on functions of lattices. -/
theorem latticeFunctionAction_one (F : Complex.FullLattice → ℂ) :
    HeckeRing.latticeFunctionAction (HeckeRing.doubleCoset 𝒮ℒ (1 : Δ)) F = F := by
  funext Λ
  rw [HeckeRing.latticeFunctionAction, Complex.FullLattice.transposeAction, latticeAction_one,
    FreeAbelianGroup.lift_apply_of]

/-- `([Γ(1) 2 Γ(1)]·F)(Λ) = F(2Λ)`. -/
theorem latticeFunctionAction_two (h2 : twoI ∈ Δ) (F : Complex.FullLattice → ℂ)
    (Λ : Complex.FullLattice) :
    HeckeRing.latticeFunctionAction (HeckeRing.doubleCoset 𝒮ℒ (⟨twoI, h2⟩ : Δ)) F Λ =
      F (Units.mk0 (2 : ℂ) two_ne_zero • Λ) := by
  rw [HeckeRing.latticeFunctionAction, Complex.FullLattice.transposeAction, latticeAction_two,
    FreeAbelianGroup.lift_apply_of]

end Lattice

end HeckeDoubleCosetSanity
