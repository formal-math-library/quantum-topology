/-
Maps that push the points of a covering space up over the integer grid.
-/
import Canon.Lemmas.Topology.CloseMaps
import Canon.Lemmas.Topology.Grid.Ends

/-!
# Pushing up over the grid

Let a group act on `X` as the deck group of a covering of a compact space, and let `τ` be a map to
the plane along which it acts by integral translations.  If each cell of `τ` retracts onto its upper
end, there are retractions that fit together equivariantly.  They carry each staircase into the
next one, a point over one square to a point over the square to the right of it or above it.  So a
point is moved up in steps of bounded size while neither coordinate decreases by more than one.

## Main results

* `Topology.Grid.exists_pushUp`
-/

universe u

open Set Topology Pointwise

namespace Topology.Grid

variable {Γ : Type*} {X : Type u} {N : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [TopologicalSpace N] {p : X → N} {τ : C(X, ℝ × ℝ)} {ν : Γ → ℤ × ℤ}

/-- The translation of a square. -/
private theorem mem_square_add {i k : ℤ × ℤ} {z : ℝ × ℝ} :
    z + ((k.1 : ℝ), (k.2 : ℝ)) ∈ square (i + k) ↔ z ∈ square i := by
  simp only [square, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add]
  push_cast
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The translation of the upper sides of a square. -/
private theorem mem_upperSides_add {i k : ℤ × ℤ} {z : ℝ × ℝ} :
    z + ((k.1 : ℝ), (k.2 : ℝ)) ∈ upperSides (i + k) ↔ z ∈ upperSides i := by
  refine and_congr mem_square_add ?_
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
  push_cast
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

variable (τ) in
/-- The upper end of the cell of a point. -/
private def upperEnd (i : ℤ × ℤ) (x : X) : Set X :=
  cell τ i x ∩ τ ⁻¹' upperSides i

/-- The translate of an upper end is the upper end of the translate. -/
private theorem smul_upperEnd [ContinuousConstSMul Γ X]
    (hν : ∀ (g : Γ) x, τ (g • x) = τ x + (((ν g).1 : ℝ), ((ν g).2 : ℝ))) (g : Γ) {i : ℤ × ℤ} {x : X}
    (hx : τ x ∈ square i) : g • upperEnd τ i x = upperEnd τ (i + ν g) (g • x) := by
  have key : ∀ (A B : Set (ℝ × ℝ)), (∀ z, z + (((ν g).1 : ℝ), ((ν g).2 : ℝ)) ∈ B ↔ z ∈ A) →
      g • (τ ⁻¹' A) = τ ⁻¹' B := fun A B h => by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, ← h, ← hν, smul_inv_smul, mem_preimage]
  have hc : g • cell τ i x = cell τ (i + ν g) (g • x) := by
    have := (Homeomorph.smul g : X ≃ₜ X).image_connectedComponentIn (s := τ ⁻¹' square i) hx
    rw [cell, cell, ← key (square i) _ fun z => mem_square_add]
    exact this
  rw [upperEnd, upperEnd, smul_set_inter, hc, key (upperSides i) _ fun z => mem_upperSides_add]

omit [TopologicalSpace X] in
/-- An equivariant choice of maps, from maps that are equivariant under the stabilisers. -/
private theorem exists_equivariant_choice {I : Type*} [MulAction Γ I] {P : I → (X → X) → Prop}
    (hP : ∀ (g : Γ) c u, P c u → P (g • c) fun x => g • u (g⁻¹ • x))
    (h : ∀ c, ∃ u, P c u ∧ ∀ g : Γ, g • c = c → ∀ x, u (g • x) = g • u x) :
    ∃ u : I → X → X, (∀ c, P c (u c)) ∧ ∀ (g : Γ) c x, u (g • c) (g • x) = g • u c x := by
  choose u hu hstab using h
  let r : I → I := fun c => (Quotient.mk (MulAction.orbitRel Γ I) c).out
  have hr : ∀ c, ∃ g : Γ, g • r c = c := fun c =>
    MulAction.orbitRel_apply.1 ((MulAction.orbitRel Γ I).symm (Quotient.mk_out c))
  choose m hm using hr
  have hrg : ∀ (g : Γ) c, r (g • c) = r c := fun g c =>
    congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))
  refine ⟨fun c x => m c • u (r c) ((m c)⁻¹ • x), fun c => ?_, fun g c x => ?_⟩
  · have := hP (m c) _ _ (hu (r c))
    rwa [hm] at this
  · show m (g • c) • u (r (g • c)) ((m (g • c))⁻¹ • g • x) = g • m c • u (r c) ((m c)⁻¹ • x)
    rw [hrg]
    have hs : ((m (g • c))⁻¹ * g * m c) • r c = r c := by
      rw [mul_smul, mul_smul, hm, inv_smul_eq_iff, ← hrg g c, hm]
    have := hstab _ _ hs ((m c)⁻¹ • x)
    rw [mul_smul _ (m c), smul_inv_smul, mul_smul] at this
    rw [this, smul_smul, smul_smul, mul_assoc _ g, mul_inv_cancel_left]

/-- Retractions of the space onto the upper ends of the cells, fitting together. -/
private theorem exists_retractions [T2Space N] [CompactSpace N] [LocallyCompactSpace X]
    [NormalSpace X] [T2Space X] [TietzeExtension.{u} X] (hp : IsQuotientCoveringMap p Γ)
    (hν : ∀ (g : Γ) x, τ (g • x) = τ x + (((ν g).1 : ℝ), ((ν g).2 : ℝ)))
    (hend : ∀ i x, τ x ∈ square i → (cell τ i x ∩ τ ⁻¹' upperSides i).IsRetractOf univ) :
    ∃ u : Set X → X → X, (∀ i x, τ x ∈ square i → Continuous (u (upperEnd τ i x)) ∧
      (∀ y, u (upperEnd τ i x) y ∈ upperEnd τ i x) ∧
        ∀ y ∈ upperEnd τ i x, u (upperEnd τ i x) y = y) ∧
      ∀ (g : Γ) S x, u (g • S) (g • x) = g • u S x := by
  have := hp.toContinuousConstSMul
  refine (exists_equivariant_choice (Γ := Γ) (I := Set X)
    (P := fun S u => (∃ i x, τ x ∈ square i ∧ upperEnd τ i x = S) →
      Continuous u ∧ (∀ y, u y ∈ S) ∧ ∀ y ∈ S, u y = y) ?_ ?_).imp
    fun u hu => ⟨fun i x hx => hu.1 _ ⟨i, x, hx, rfl⟩, hu.2⟩
  · rintro g S u hu ⟨i, x, hx, hS⟩
    obtain ⟨hc, hmem, hfix⟩ := hu ⟨i + ν g⁻¹, g⁻¹ • x, by rwa [hν, mem_square_add],
      by rw [← smul_upperEnd hν _ hx, hS, inv_smul_smul]⟩
    refine ⟨by fun_prop, fun y => smul_mem_smul_set (hmem _), fun y hy => ?_⟩
    show g • u (g⁻¹ • y) = y
    rw [hfix _ (mem_smul_set_iff_inv_smul_mem.1 hy), smul_inv_smul]
  · intro S
    by_cases hS : ∃ i x, τ x ∈ square i ∧ upperEnd τ i x = S
    · obtain ⟨i, x, hx, rfl⟩ := hS
      obtain ⟨-, r, hr, hrS, hrfix⟩ := hend i x hx
      rw [continuousOn_univ] at hr
      have hclosed : IsClosed (upperEnd τ i x) := by
        have : upperEnd τ i x = {y | r y = y} :=
          subset_antisymm (fun y hy => hrfix hy) fun y (hy : r y = y) => hy ▸ hrS (mem_univ y)
        exact this ▸ isClosed_eq hr continuous_id
      have : TietzeExtension.{u} (upperEnd τ i x) := .of_retract
        ⟨Subtype.val, continuous_subtype_val⟩ ⟨fun y => ⟨r y, hrS (mem_univ y)⟩, by fun_prop⟩
        (ContinuousMap.ext fun y => Subtype.ext (hrfix y.2))
      have hstab : ∀ h ∈ MulAction.stabilizer Γ (upperEnd τ i x), ∀ y ∈ upperEnd τ i x,
          h • y ∈ upperEnd τ i x := fun h hh y hy => by
        rw [← MulAction.mem_stabilizer_iff.1 hh]
        exact smul_mem_smul_set hy
      obtain ⟨g, hgS, hgH, hg⟩ := hp.exists_equivariant_extension
        (MulAction.stabilizer Γ (upperEnd τ i x)) hclosed hstab hstab continuousOn_id
        (mapsTo_id _) fun _ _ _ _ => rfl
      exact ⟨g, fun _ => ⟨g.continuous, hgS, hg⟩, hgH⟩
    · exact ⟨id, fun h => absurd h hS, fun _ _ _ => rfl⟩

/-- The translates of a staircase by deck transformations that keep the sum of the coordinates. -/
private theorem smul_mem_staircase
    (hν : ∀ (g : Γ) x, τ (g • x) = τ x + (((ν g).1 : ℝ), ((ν g).2 : ℝ))) {g : Γ}
    (hg : (ν g).1 + (ν g).2 = 0) {c : ℤ} {x : X} (hx : x ∈ staircase τ 1 1 c) :
    g • x ∈ staircase τ 1 1 c := by
  have hv : ∀ i, value 1 1 (i + ν g) = value 1 1 i := fun i => by
    simp only [value, Prod.fst_add, Prod.snd_add, Nat.cast_one, one_mul]
    omega
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx.2
  refine ⟨mem_biUnion (x := i + ν g) ?_ ?_, mem_biUnion (x := j + ν g) ?_ ?_⟩
  · exact (show c ≤ value 1 1 i from hi).trans_eq (hv i).symm
  · rwa [mem_preimage, hν, mem_square_add]
  · exact (hv j).trans_lt (show value 1 1 j < c from hj)
  · rwa [mem_preimage, hν, mem_square_add]

/-- **Pushing up.**  If the space retracts onto the staircases and onto the upper ends of the cells,
continuous maps `Y 0, Y 1, …` carry it into the staircases, each point moving by a bounded distance
at a time, while no coordinate decreases by more than one. -/
theorem exists_pushUp [T2Space N] [CompactSpace N] [LocallyCompactSpace X] [NormalSpace X]
    [T2Space X] [TietzeExtension.{u} X] (hp : IsQuotientCoveringMap p Γ)
    (hν : ∀ (g : Γ) x, τ (g • x) = τ x + (((ν g).1 : ℝ), ((ν g).2 : ℝ)))
    (hloc : ∀ i, LocallyConnectedSpace (τ ⁻¹' square i))
    (hK : (staircase τ 1 1 0).IsRetractOf univ)
    (hend : ∀ i x, τ x ∈ square i → (cell τ i x ∩ τ ⁻¹' upperSides i).IsRetractOf univ) :
    ∃ Y : ℕ → C(X, X),
      (∀ n (g : Γ), (ν g).1 + (ν g).2 = 0 → ∀ x, Y n (g • x) = g • Y n x) ∧
      (AreClose Γ (fun q : ℕ × X => Y q.1 q.2) fun q => Y (q.1 + 1) q.2) ∧
      (∀ (n : ℕ) x, (τ (Y n x)).1 + (τ (Y n x)).2 ∈ Icc (n : ℝ) (n + 2)) ∧
      ∀ n x, (τ (Y 0 x)).1 - 1 ≤ (τ (Y n x)).1 ∧ (τ (Y 0 x)).2 - 1 ≤ (τ (Y n x)).2 := by
  classical
  have := hp.toContinuousConstSMul
  obtain ⟨u, hu, hug⟩ := exists_retractions hp hν hend
  -- the map of the points over the squares of one value
  let ρ : ℤ → X → X := fun c y =>
    if h : ∃ i, value 1 1 i = c ∧ τ y ∈ square i then u (upperEnd τ h.choose y) y else y
  have hρ : ∀ {i y}, τ y ∈ square i → ρ (value 1 1 i) y = u (upperEnd τ i y) y := by
    intro i y hy
    have h : ∃ j, value 1 1 j = value 1 1 i ∧ τ y ∈ square j := ⟨i, rfl, hy⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h]
    by_cases hij : h.choose = i
    · rw [hij]
    · obtain ⟨hj, hyj⟩ := h.choose_spec
      rw [(hu _ y hyj).2.2 y ⟨mem_cell τ hyj,
          mem_upperSides_of_le_value one_pos one_pos hij hj.le hyj hy⟩,
        (hu _ y hy).2.2 y ⟨mem_cell τ hy,
          mem_upperSides_of_le_value one_pos one_pos (Ne.symm hij) hj.ge hy hyj⟩]
  have hρmem : ∀ {i y}, τ y ∈ square i → τ (ρ (value 1 1 i) y) ∈ upperSides i := fun hy => by
    rw [hρ hy]
    exact ((hu _ _ hy).2.1 _).2
  have hρc : ∀ c, ContinuousOn (ρ c) (⋃ i : {i // value 1 1 i = c}, τ ⁻¹' square i.1) := by
    refine fun c => ((locallyFinite_preimage_square τ).comp_injective
      Subtype.val_injective).continuousOn_iUnion
        (fun i => (isClosed_square _).preimage τ.continuous) ?_
    rintro ⟨i, rfl⟩
    refine continuousOn_preimage_square τ fun x hx =>
      (hu i x hx).1.continuousOn.congr fun y hy => ?_
    rw [hρ (cell_subset τ i x hy), upperEnd, upperEnd, cell_eq τ hy]
  have hρg : ∀ (g : Γ) {i y}, τ y ∈ square i →
      ρ (value 1 1 (i + ν g)) (g • y) = g • ρ (value 1 1 i) y := fun g i y hy => by
    rw [hρ hy, hρ (by rwa [hν, mem_square_add]), ← smul_upperEnd hν g hy, hug]
  -- points of a staircase lie over squares of its value
  have hval : ∀ {c x}, x ∈ staircase τ 1 1 c → ∃ i, value 1 1 i = c ∧ τ x ∈ square i := fun hx =>
    exists_mem_square_of_value_eq hx.1 (lowerRegion_mono τ 1 1 (by omega) hx.2)
  have hnext : ∀ (n : ℕ) (f : {f : C(X, X) // ∀ x, f x ∈ staircase τ 1 1 n}),
      ∃ f' : {f : C(X, X) // ∀ x, f x ∈ staircase τ 1 1 (n + 1 : ℕ)},
        ∀ x, f'.1 x = ρ n (f.1 x) := by
    rintro n ⟨f, hf⟩
    refine ⟨⟨⟨fun x => ρ n (f x), ?_⟩, fun x => ?_⟩, fun _ => rfl⟩
    · refine (hρc n).comp_continuous f.continuous fun x => ?_
      obtain ⟨i, hi, hxi⟩ := hval (hf x)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
    · obtain ⟨i, hi, hxi⟩ := hval (hf x)
      have := mem_staircase_of_mem_upperSides (hρmem hxi)
      rwa [hi] at this
  choose next hnext using hnext
  -- the first map
  let H : Subgroup Γ :=
    { carrier := {g | ∀ x, (τ (g • x)).1 + (τ (g • x)).2 = (τ x).1 + (τ x).2}
      mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hg, hh]
      one_mem' := fun x => by rw [one_smul]
      inv_mem' := fun {g} hg x => by rw [← hg (g⁻¹ • x), smul_inv_smul] }
  have hH : ∀ g ∈ H, ∀ x : X, (ν g).1 + (ν g).2 = 0 := fun g hg x => by
    have h1 : (τ (g • x)).1 + (τ (g • x)).2 = (τ x).1 + (τ x).2 := hg x
    rw [hν, Prod.fst_add, Prod.snd_add] at h1
    exact_mod_cast (show ((ν g).1 : ℝ) + (ν g).2 = 0 by dsimp only at h1; linarith)
  obtain ⟨-, r, hr, hrK, hrfix⟩ := hK
  rw [continuousOn_univ] at hr
  have : TietzeExtension.{u} (staircase τ 1 1 0) := .of_retract
    ⟨Subtype.val, continuous_subtype_val⟩ ⟨fun y => ⟨r y, hrK (mem_univ y)⟩, by fun_prop⟩
    (ContinuousMap.ext fun y => Subtype.ext (hrfix y.2))
  obtain ⟨Y₀, hY₀, hY₀H, -⟩ := hp.exists_equivariant_extension H (Z := ∅) (Y := staircase τ 1 1 0)
    (f := id) isClosed_empty (by simp) (fun h hh y hy => smul_mem_staircase hν (hH h hh y) hy)
    (continuousOn_empty _) (mapsTo_empty _ _) (by simp)
  let Z : ∀ n : ℕ, {f : C(X, X) // ∀ x, f x ∈ staircase τ 1 1 n} := fun n => Nat.rec
    ⟨Y₀, hY₀⟩ (fun n f => next n f) n
  have hZ : ∀ n x, (Z (n + 1)).1 x = ρ n ((Z n).1 x) := fun n => hnext n (Z n)
  -- a compact set for the steps
  obtain ⟨K₀, hK₀, hK₀cov⟩ := hp.exists_isCompact_forall_mem_smul
  have hfin := (locallyFinite_preimage_square τ).finite_nonempty_inter_compact hK₀
  refine ⟨fun n => (Z n).1, fun n g hg x => ?_,
    ⟨K₀ ∪ ⋃ i ∈ hfin.toFinset, ρ (value 1 1 i) '' (K₀ ∩ τ ⁻¹' square i),
      hK₀.union (hfin.toFinset.isCompact_biUnion fun i _ => (hK₀.inter_right
        ((isClosed_square i).preimage τ.continuous)).image_of_continuousOn ((hρc _).mono
          fun y hy => mem_iUnion.2 ⟨⟨i, rfl⟩, hy.2⟩)), fun ⟨n, x⟩ => ?_⟩,
    fun n x => ?_, fun n x => ?_⟩
  · induction n with
    | zero =>
      refine hY₀H g (fun y => ?_) x
      rw [hν, Prod.fst_add, Prod.snd_add]
      have : ((ν g).1 : ℝ) + (ν g).2 = 0 := by exact_mod_cast hg
      dsimp only
      linarith
    | succ n ih =>
      obtain ⟨i, hi, hxi⟩ := hval ((Z n).2 x)
      have hv : value 1 1 (i + ν g) = value 1 1 i := by
        simp only [value, Prod.fst_add, Prod.snd_add, Nat.cast_one, one_mul]
        omega
      show (Z (n + 1)).1 (g • x) = g • (Z (n + 1)).1 x
      have := hρg g hxi
      rw [hv, hi] at this
      rw [hZ, hZ, show (Z n).1 (g • x) = g • (Z n).1 x from ih, this]
  · obtain ⟨i, hi, hxi⟩ := hval ((Z n).2 x)
    obtain ⟨g, k, hk, hkx⟩ := hK₀cov ((Z n).1 x)
    replace hkx : g • k = (Z n).1 x := hkx
    have hki : τ k ∈ square (i - ν g) := by
      rw [← mem_square_add (k := ν g), ← hν, hkx, sub_add_cancel]
      exact hxi
    refine ⟨g, ⟨k, .inl hk, hkx⟩, ρ (value 1 1 (i - ν g)) k, .inr (mem_biUnion
      (hfin.mem_toFinset.2 ⟨k, hki, hk⟩) (mem_image_of_mem _ ⟨hk, hki⟩)), ?_⟩
    show g • _ = (Z (n + 1)).1 x
    rw [hZ, ← hkx, ← hρg g hki, sub_add_cancel, hi]
  · obtain ⟨i, hi, ⟨a, b⟩, c, d⟩ := hval ((Z n).2 x)
    have : (i.1 : ℝ) + i.2 = n := by
      simp only [value, Nat.cast_one, one_mul] at hi
      exact_mod_cast hi
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨i₀, hi₀, hxi₀⟩ := hval ((Z 0).2 x)
    obtain ⟨i, -, hxi, h1, h2⟩ : ∃ i, value 1 1 i = n ∧ τ ((Z n).1 x) ∈ square i ∧
        i₀.1 ≤ i.1 ∧ i₀.2 ≤ i.2 := by
      induction n with
      | zero => exact ⟨i₀, hi₀, hxi₀, le_rfl, le_rfl⟩
      | succ n ih =>
        obtain ⟨i, hi, hxi, h1, h2⟩ := ih
        obtain ⟨⟨⟨a, b⟩, c, d⟩, h⟩ := hρmem hxi
        rw [hi, ← hZ] at a b c d h
        simp only [value, Nat.cast_one, one_mul] at hi
        rcases h with h | h
        · refine ⟨(i.1 + 1, i.2), ?_, ⟨⟨?_, ?_⟩, c, d⟩, ?_, h2⟩
          · simp only [value, Nat.cast_one, one_mul]; push_cast; omega
          · push_cast; exact h.ge
          · push_cast; linarith [h.le]
          · exact h1.trans (by simp)
        · refine ⟨(i.1, i.2 + 1), ?_, ⟨⟨a, b⟩, ?_, ?_⟩, h1, ?_⟩
          · simp only [value, Nat.cast_one, one_mul]; push_cast; omega
          · push_cast; exact h.ge
          · push_cast; linarith [h.le]
          · exact h2.trans (by simp)
    obtain ⟨⟨-, b⟩, -, d⟩ := hxi₀
    obtain ⟨⟨a', -⟩, c', -⟩ := hxi
    have h1' : (i₀.1 : ℝ) ≤ i.1 := by exact_mod_cast h1
    have h2' : (i₀.2 : ℝ) ≤ i.2 := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

end Topology.Grid
