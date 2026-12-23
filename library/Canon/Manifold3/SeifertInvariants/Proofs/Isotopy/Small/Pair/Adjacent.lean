/-
The marked squares of a grid with commutative group are adjacent.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.PrimitiveRelator
import Canon.Lemmas.Manifold3.SeifertIsotopy.PairRotation
import Canon.Lemmas.Surface.Curve
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridCocycle

/-!
# Commutativity puts the marked squares side by side

In grid position two compact curves, each connected, force the periods to be the kernel of a
homomorphism to `ℤ/N` under which both steps of the grid are units.  An upright line then reads a
rotation word in two letters, one for each side of the marked squares; the group with this relator
is a quotient of the group off the marked squares in which both curves die.  If that is commutative,
the residue dichotomy puts the squares side by side.

## Main results

* `Manifold3.SeifertIsotopy.GridPosition.exists_residue`: the periods as a kernel.
* `Manifold3.SeifertIsotopy.GridPosition.isSideBySide_or_transpose`
* `Manifold3.SeifertIsotopy.isSideBySide_or_transpose_of_isSideDisc`
-/

open Set Function Topology
open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L F c₁ c₂ : Set M} {g : GridData} {Ψ : ℝ × ℝ → M}

/-- The holes are a closed set. -/
theorem GridData.isClosed_holes (g : GridData) : IsClosed g.holes := by
  refine Metric.isClosed_of_pairwise_le_dist one_pos ?_
  rintro z ⟨v, -, hz⟩ w ⟨v', -, hw⟩ hne
  obtain ⟨a, rfl⟩ : ∃ a, z = squareCentre a := hz.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = squareCentre b := hw.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hab : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (congrArg squareCentre (Prod.ext h.1 h.2))
  simp only [Prod.dist_eq, squareCentre, dist_add_right, Real.dist_eq, le_max_iff]
  refine hab.imp (fun h => ?_) fun h => ?_ <;>
    · rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)

/-- A connected curve of upright lines has a period one step to the side. -/
theorem GridPosition.exists_mem_fst_eq_one (hΨ : GridPosition L F c₁ c₂ g Ψ) (hc : IsPreconnected c₁)
    (hcF : c₁ ⊆ F) (hFL : F ⊆ L) : ∃ v ∈ g.lattice, v.1 = 1 := by
  by_contra hcon
  set H := g.lattice.map (AddMonoidHom.fst ℤ ℤ)
  have h1 : (1 : ℤ) ∉ H := fun ⟨v, hv, h⟩ => hcon ⟨v, hv, h⟩
  let near : Prop → Set (ℝ × ℝ) := fun p =>
    {z | ∃ n : ℤ, (n ∈ H ↔ p) ∧ |z.1 - n| < 1 / 2} \ g.holes
  have hopen : ∀ p, ∃ O, IsOpen O ∧ Ψ '' near p = O ∩ L := fun p => by
    refine hΨ.isOpen_image _ (fun z hz => hz.2) (IsOpen.sdiff ?_ g.isClosed_holes)
    simp only [ofPred_exists]
    refine isOpen_iUnion fun n => ?_
    by_cases h : n ∈ H ↔ p
    · simpa [h] using isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    · simp [h]
  obtain ⟨O, hO, eO⟩ := hopen True
  obtain ⟨O', hO', eO'⟩ := hopen False
  have hline : ∀ n : ℤ, ((n : ℝ), (0 : ℝ)) ∉ g.holes := fun n =>
    notMem_holes_of_integer g (Or.inl ⟨n, rfl⟩)
  have hin : ∀ (p : Prop) (n : ℤ), (n ∈ H ↔ p) → ∀ z : ℝ × ℝ, z.1 = n → z ∉ g.holes →
      Ψ z ∈ Ψ '' near p := fun p n hn z hz hzh =>
    mem_image_of_mem _ ⟨⟨n, hn, by simp [hz]⟩, hzh⟩
  have hcover : c₁ ⊆ O ∪ O' := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hΨ.image_eq.symm ▸ hcF hx
    obtain ⟨n, hn⟩ := (hΨ.preimage_upright z hz).1 hx
    by_cases h : n ∈ H
    · exact Or.inl (eO ▸ hin True n (iff_true_intro h) z hn hz).1
    · exact Or.inr (eO' ▸ hin False n (iff_false_intro h) z hn hz).1
  have hmem : ∀ n : ℤ, Ψ ((n : ℝ), (0 : ℝ)) ∈ c₁ := fun n =>
    (hΨ.preimage_upright _ (hline n)).2 ⟨n, rfl⟩
  obtain ⟨x, hx, hxO, hxO'⟩ := hc O O' hO hO' hcover
    ⟨_, hmem 0, (eO ▸ hin True 0 (iff_true_intro H.zero_mem) _ rfl (hline 0)).1⟩
    ⟨_, hmem 1, (eO' ▸ hin False 1 (iff_false_intro h1) _ rfl (hline 1)).1⟩
  have h1' : x ∈ Ψ '' near True := eO ▸ ⟨hxO, hFL (hcF hx)⟩
  have h2' : x ∈ Ψ '' near False := eO' ▸ ⟨hxO', hFL (hcF hx)⟩
  obtain ⟨z, ⟨⟨n, hn, hzn⟩, hz⟩, rfl⟩ := h1'
  obtain ⟨w, ⟨⟨n', hn', hwn⟩, hw⟩, e⟩ := h2'
  obtain ⟨m, hm⟩ := (hΨ.preimage_upright z hz).1 hx
  obtain ⟨m', hm'⟩ := (hΨ.preimage_upright w hw).1 (e ▸ hx)
  have hint : ∀ a b : ℤ, |(a : ℝ) - b| < 1 / 2 → a = b := fun a b h => by
    rw [abs_lt] at h
    have h' : ((b - 1 : ℤ) : ℝ) < a ∧ (a : ℝ) < (b + 1 : ℤ) := by push_cast; constructor <;> linarith
    simp only [Int.cast_lt] at h'
    omega
  obtain rfl := hint m n (hm ▸ hzn)
  obtain rfl := hint m' n' (hm' ▸ hwn)
  obtain ⟨v, hv, rfl⟩ := (hΨ.apply_eq_iff z w hz hw).1 e.symm
  rw [Prod.fst_add, hm, ← Int.cast_add, Int.cast_inj] at hm'
  refine hn'.1 ?_
  rw [← hm']
  exact H.add_mem (hn.2 trivial) ⟨v, hv, rfl⟩

/-- A compact curve of upright lines has a period along them. -/
theorem GridPosition.exists_mem_fst_eq_zero (hΨ : GridPosition L F c₁ c₂ g Ψ) (hc : IsCompact c₁)
    (hcF : c₁ ⊆ F) {u : ℤ × ℤ} (hu : u ∈ g.lattice) (hu1 : u.1 = 1) :
    ∃ k : ℤ, k ≠ 0 ∧ (0, k) ∈ g.lattice := by
  by_contra hcon
  have hmul : ∀ v ∈ g.lattice, v.2 = v.1 * u.2 := fun v hv => by
    by_contra h
    refine hcon ⟨v.2 - v.1 * u.2, sub_ne_zero.2 h, ?_⟩
    convert g.lattice.sub_mem hv (g.lattice.zsmul_mem hu v.1) using 1
    ext <;> simp [hu1]
  let U : ℕ → Set (ℝ × ℝ) := fun n => {z | |z.2 - z.1 * u.2| < n} \ g.holes
  have hU : ∀ n, ∃ O, IsOpen O ∧ Ψ '' U n = O ∩ L := fun n =>
    hΨ.isOpen_image _ (fun z hz => hz.2) ((isOpen_lt (continuous_snd.sub
      (continuous_fst.mul continuous_const)).abs continuous_const).sdiff g.isClosed_holes)
  choose O hO eO using hU
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O hO fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hΨ.image_eq.symm ▸ hcF hx
    obtain ⟨n, hn⟩ := exists_nat_gt |z.2 - z.1 * u.2|
    exact mem_iUnion.2 ⟨n, (eO n ▸ mem_image_of_mem Ψ (show z ∈ U n from ⟨hn, hz⟩)).1⟩
  set B := t.sup id
  have hline : ((0 : ℝ), (B : ℝ)) ∉ g.holes := notMem_holes_of_integer g (Or.inl ⟨0, by simp⟩)
  have hx : Ψ ((0 : ℝ), (B : ℝ)) ∈ c₁ := (hΨ.preimage_upright _ hline).2 ⟨0, by simp⟩
  have hxL : Ψ ((0 : ℝ), (B : ℝ)) ∈ L := by
    obtain ⟨O', -, e⟩ := hΨ.isOpen_image g.holesᶜ subset_rfl g.isClosed_holes.isOpen_compl
    exact (e ▸ mem_image_of_mem Ψ hline).2
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨w, ⟨hwn, hwh⟩, e⟩ : Ψ ((0 : ℝ), (B : ℝ)) ∈ Ψ '' U n := by
    rw [eO n]
    exact ⟨hxn, hxL⟩
  obtain ⟨v, hv, hwv⟩ := (hΨ.apply_eq_iff _ w hline hwh).1 e.symm
  have hnB : (n : ℝ) ≤ B := by exact_mod_cast Finset.le_sup (f := id) hn
  rw [hwv] at hwn
  simp [hmul v hv] at hwn
  exact absurd (Nat.cast_le.1 hnB) (not_le.2 hwn)

/-- **The periods as a kernel.** Two connected curves, one of them compact, make the periods the
vertices of class zero in some `ℤ/N`, both steps being units. -/
theorem GridPosition.exists_residue (hΨ : GridPosition L F c₁ c₂ g Ψ) (hFL : F ⊆ L)
    (hc₁ : IsPreconnected c₁) (hc₂ : IsPreconnected c₂) (hc : IsCompact c₁) (h₁ : c₁ ⊆ F)
    (h₂ : c₂ ⊆ F) :
    ∃ (N : ℕ) (φ : ℤ × ℤ →+ ZMod N), 2 ≤ N ∧ φ (1, 0) = 1 ∧ IsUnit (φ (0, 1)) ∧
      (∀ v, v ∈ g.lattice ↔ φ v = 0) ∧ ∃ v ∈ g.lattice, v.2 = 1 := by
  obtain ⟨u, hu, hu1⟩ := hΨ.exists_mem_fst_eq_one hc₁ h₁ hFL
  obtain ⟨w, hw, hw1⟩ : ∃ v ∈ g.lattice, v.2 = 1 := by
    obtain ⟨v, hv, h⟩ := hΨ.transpose.exists_mem_fst_eq_one hc₂ h₂ hFL
    rw [← v.swap_swap, GridData.swap_mem_lattice_transpose] at hv
    exact ⟨v.swap, hv, h⟩
  obtain ⟨k, hk, hk0⟩ := hΨ.exists_mem_fst_eq_zero hc h₁ hu hu1
  -- the periods on the level lines
  obtain ⟨n, hn⟩ := Int.subgroup_cyclic (g.lattice.comap (AddMonoidHom.inl ℤ ℤ))
  rw [← AddSubgroup.zmultiples_eq_closure] at hn
  have hH : ∀ x : ℤ, (x, 0) ∈ g.lattice ↔ (n.natAbs : ℤ) ∣ x := fun x => by
    rw [Int.natAbs_dvd, ← Int.mem_zmultiples_iff, ← hn]
    rfl
  have hred : ∀ v : ℤ × ℤ, v ∈ g.lattice ↔ (v.1 - w.1 * v.2, 0) ∈ g.lattice := fun v => by
    rw [show ((v.1 - w.1 * v.2, 0) : ℤ × ℤ) = v - v.2 • w by ext <;> simp [hw1, mul_comm],
      sub_eq_add_neg, AddSubgroup.add_mem_cancel_right _ (g.lattice.neg_mem
        (g.lattice.zsmul_mem hw _))]
  set N := n.natAbs
  have hN0 : N ≠ 0 := fun h0 => by
    have a1 := (hH _).1 ((hred _).1 hk0)
    have a2 := (hH _).1 ((hred _).1 hu)
    rw [h0, Nat.cast_zero, zero_dvd_iff] at a1 a2
    simp [hk] at a1
    rw [hu1, a1] at a2
    simp at a2
  let φ : ℤ × ℤ →+ ZMod N :=
    { toFun := fun v => ((v.1 - w.1 * v.2 : ℤ) : ZMod N)
      map_zero' := by simp
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring }
  have hker : ∀ v, v ∈ g.lattice ↔ φ v = 0 := fun v => by
    rw [hred, hH, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  have hN : 2 ≤ N := by
    by_contra h
    have h1 : N = 1 := by omega
    exact hΨ.snd_sub_fst ((hred _).2 ((hH _).2 (by rw [h1]; exact one_dvd _)))
  refine ⟨N, φ, hN, by simp [φ], ?_, hker, w, hw, hw1⟩
  refine IsUnit.of_mul_eq_one (-(u.2 : ZMod N)) ?_
  have h := (hker u).1 hu
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hu1] at h ⊢
  push_cast at h ⊢
  linear_combination -h

/-- The relations that kill a rotation word. -/
abbrev rotationRelations (L l h : ℕ) : Subgroup (FreeGroup Bool) :=
  Subgroup.normalClosure {FreeGroup.mk (rotationWord L l h)}

/-- The crossing at the class `r`: the second letter, after the first one for the `l` classes from
`a` on. -/
def crossingValue {N : ℕ} (l : ℕ) (s a r : ZMod N) :
    FreeGroup Bool ⧸ rotationRelations N l s.val :=
  QuotientGroup.mk' _ ((if (r - a).val < l then .of true else 1) * .of false)

theorem crossingValue_add_one {N : ℕ} [Fact (1 < N)] {l : ℕ} {s a r : ZMod N} (h : r + 1 ≠ a)
    (h' : r + 1 ≠ a + l) : crossingValue l s a r = crossingValue l s a (r + 1) := by
  have hk : (r - a).val + 1 < N := by
    refine lt_of_le_of_ne (ZMod.val_lt _) fun e => h ?_
    have := congrArg (fun m : ℕ => (m : ZMod N)) e
    simp at this
    linear_combination this
  have hk1 : (r + 1 - a).val = (r - a).val + 1 := by
    rw [show r + 1 - a = r - a + 1 by ring, ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hk]
  have hk2 : (r - a).val + 1 ≠ l := fun e => h' (by
    have := congrArg (fun m : ℕ => (m : ZMod N)) e
    simp at this
    linear_combination this)
  simp only [crossingValue, hk1]
  rw [if_congr (show (r - a).val < l ↔ (r - a).val + 1 < l by omega) rfl rfl]

/-- The crossings along an upright line spell the rotation word, so have a potential. -/
theorem exists_potential {N : ℕ} [Fact (1 < N)] {l : ℕ} (hlN : l < N) {s : ZMod N}
    (hs : IsUnit s) (a : ZMod N) :
    ∃ P : ZMod N → FreeGroup Bool ⧸ rotationRelations N l s.val,
      ∀ r, P (r + s) = P r * crossingValue l s a r := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  let W : ℕ → FreeGroup Bool ⧸ rotationRelations N l s.val := fun n =>
    QuotientGroup.mk' _ (FreeGroup.mk ((List.range n).flatMap fun k =>
      (strandGaps N l s.val k).map (fun _ => (true, true)) ++ [(false, true)]))
  have hgaps : ∀ k, (strandGaps N l s.val k).map (fun _ => ((true, true) : Bool × Bool)) =
      if k * s.val % N < l then [(true, true)] else [] := fun k => by
    have e : ∀ g ∈ List.range l,
        decide (g % N = k * s.val % N) = decide (g = k * s.val % N) := fun g hg => by
      rw [Nat.mod_eq_of_lt ((List.mem_range.1 hg).trans hlN)]
    rw [strandGaps, List.filter_congr e, List.filter_eq, List.Nodup.count List.nodup_range]
    simp only [List.mem_range]
    split_ifs <;> rfl
  have hW : ∀ k : ℕ, W (k + 1) = W k * crossingValue l s a (a + (k : ZMod N) * s) := fun k => by
    have hv : (a + (k : ZMod N) * s - a).val = k * s.val % N := by
      rw [add_sub_cancel_left, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    simp only [W, crossingValue, hv, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, hgaps k, ← map_mul]
    rw [← FreeGroup.mul_mk]
    split_ifs
    · rw [← FreeGroup.mul_mk (L₁ := [(true, true)]) (L₂ := [(false, true)])]
      rfl
    · rw [List.nil_append, one_mul]
      rfl
  refine ⟨fun r => W ((r - a) * t).val, fun r => ?_⟩
  set k := ((r - a) * t).val with hk
  have hr : a + (k : ZMod N) * s = r := by
    rw [hk, ZMod.natCast_zmod_val]
    linear_combination (r - a) * ht
  have hk' : ((r + s - a) * t).val = (k + 1) % N := by
    rw [show (r + s - a) * t = (r - a) * t + 1 by linear_combination ht, ZMod.val_add,
      ZMod.val_one]
  simp only [hk']
  rw [← congrArg (crossingValue l s a) hr, ← hk, ← hW]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt ((r - a) * t))).eq_or_lt with e | e
  · rw [Nat.succ_eq_add_one, ← hk] at e
    rw [e, Nat.mod_self]
    simp only [W, List.range_zero, List.flatMap_nil, ← FreeGroup.one_eq_mk, map_one]
    rw [eq_comm, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.subset_normalClosure (by rw [rotationWord]; rfl)
  · rw [Nat.succ_eq_add_one, ← hk] at e
    rw [Nat.mod_eq_of_lt e]

/-- **Adjacency.** In grid position with connected compact curves, a commutative group off the
marked squares puts them side by side in one direction or the other. -/
theorem GridPosition.isSideBySide_or_transpose (hΨ : GridPosition L F c₁ c₂ g Ψ) (hFL : F ⊆ L)
    (hc₁ : IsPreconnected c₁) (hc₂ : IsPreconnected c₂) (hc : IsCompact c₁) (h₁ : c₁ ⊆ F)
    (h₂ : c₂ ⊆ F) (hcomm : IsCommutativeOff F c₁ c₂) :
    g.IsSideBySide ∨ g.transpose.IsSideBySide := by
  obtain ⟨N, φ, hN, hφ, hs, hker, hlevel⟩ := hΨ.exists_residue hFL hc₁ hc₂ hc h₁ h₂
  have : Fact (1 < N) := ⟨hN⟩
  set f := φ g.fst with hf
  set s := φ (0, 1) with hsdef
  set l := (φ g.snd - f).val with hl
  have hlN : l < N := ZMod.val_lt _
  have hlZ : (l : ZMod N) = φ g.snd - f := ZMod.natCast_zmod_val _
  have hl0 : 0 < l := by
    rw [hl, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, ← map_sub, ← hker]
    exact hΨ.snd_sub_fst
  -- the quotient by the word along an upright line
  let gate := crossingValue l s (f + 1)
  have hgate : ∀ r, r ≠ φ g.fst → r ≠ φ g.snd → gate r = gate (r + 1) := fun r hr hr' =>
    crossingValue_add_one (fun e => hr (by rw [← hf]; linear_combination e))
      (fun e => hr' (by linear_combination e + hlZ))
  obtain ⟨P, hP⟩ := exists_potential hlN hs (f + 1)
  obtain ⟨x, ρ, hρ₁, hρ₂, hρ⟩ := hΨ.exists_hom hFL φ hφ hker hlevel gate hgate P hP
  have hgg : ∀ r r', Commute (gate r) (gate r') := fun r r' => by
    obtain ⟨a, ha⟩ := hρ r
    obtain ⟨b, hb⟩ := hρ r'
    have : Commute (gate r)⁻¹ (gate r')⁻¹ := by
      rw [← ha, ← hb]
      exact hcomm x _ ρ hρ₁ hρ₂ a b
    simpa using this.inv_inv
  let π := QuotientGroup.mk' (rotationRelations N l s.val)
  have hcb : Commute (π (.of true)) (π (.of false)) := by
    have := hgg (f + 1) (f + 1 + l)
    simp only [gate, crossingValue, sub_self, ZMod.val_zero, hl0, if_true, add_sub_cancel_left,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlN, lt_irrefl, if_false, one_mul, map_mul] at this
    have h := this.mul_left ((Commute.refl (π (.of false))).inv_left)
    rwa [mul_inv_cancel_right] at h
  have hmem : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈ rotationRelations N l s.val := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact hcb.symm
  -- the residue
  have hh : Nat.Coprime s.val N := by
    obtain ⟨u, hu⟩ := hs
    rw [← hu]
    exact ZMod.val_coe_unit_coprime u
  obtain ⟨-, -, h3, h4⟩ := rotationWord_prefix (L := N) (l := l) (h := s.val) N
  rw [(flatMap_strandGaps_perm (by omega) hh).length_eq, List.length_range] at h4
  have hcop : Nat.Coprime l N := by
    have hb : (FreeGroup.falseSum (FreeGroup.mk (rotationWord N l s.val))).toAdd = (N : ℤ) := h3
    have hc : (FreeGroup.trueSum (FreeGroup.mk (rotationWord N l s.val))).toAdd = (l : ℤ) := h4
    have := FreeGroup.gcd_eq_one_of_commutator_mem_normalClosure (Or.inl (by omega)) hmem
    rw [hb, hc, Int.gcd_natCast_natCast] at this
    exact Nat.Coprime.symm this
  have hres := rotationWord_residue hN hl0 hcop hh hmem
  rw [hlZ, ZMod.natCast_zmod_val] at hres
  have hside : ∀ e : ℤ × ℤ, φ g.snd - f = φ e →
      g.fst + e - g.snd ∈ g.lattice := fun e he => by
    rw [hker, map_sub, map_add, ← he, ← hf]
    abel
  have hside' : ∀ e : ℤ × ℤ, φ g.snd - f = -φ e →
      g.snd + e - g.fst ∈ g.lattice := fun e he => by
    rw [hker, map_sub, map_add, ← hf]
    linear_combination he
  rcases hres with h | h | h | h
  · exact Or.inl ⟨_, hside (1, 0) (by rw [h, hφ]), Or.inl (by abel)⟩
  · exact Or.inl ⟨_, hside' (1, 0) (by rw [h, hφ]), Or.inr (by abel)⟩
  · refine Or.inr ⟨_, GridData.swap_mem_lattice_transpose.2 (hside (0, 1) h), Or.inl ?_⟩
    exact (congrArg Prod.swap (show g.snd + (g.fst + (0, 1) - g.snd) = g.fst + (0, 1) by abel) :)
  · refine Or.inr ⟨_, GridData.swap_mem_lattice_transpose.2 (hside' (0, 1) h), Or.inr ?_⟩
    exact (congrArg Prod.swap (show g.fst + (g.snd + (0, 1) - g.fst) = g.snd + (0, 1) by abel) :)

/-- Commutativity off the curve puts the squares of a grid of two side discs side by side. -/
theorem isSideBySide_or_transpose_of_isSideDisc [T2Space M] {γ A A' n n' : Set M}
    (hn : IsSideDisc L A n) (hnγ : Disjoint n γ) (hn' : IsSideDisc L A' n')
    (hn'γ : Disjoint n' γ) (hcomm : IsCommutativeOff (L \ γ) (n ∩ L) (n' ∩ L))
    (hΨ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ) :
    g.IsSideBySide ∨ g.transpose.IsSideBySide :=
  hΨ.isSideBySide_or_transpose sdiff_subset
    hn.1.1.isSimpleClosedCurve_inter.isConnected.isPreconnected
    hn'.1.1.isSimpleClosedCurve_inter.isConnected.isPreconnected
    hn.1.1.isSimpleClosedCurve_inter.isCompact
    (fun _ hx => ⟨hx.2, disjoint_left.1 hnγ hx.1⟩)
    (fun _ hx => ⟨hx.2, disjoint_left.1 hn'γ hx.1⟩) hcomm

end Manifold3.SeifertIsotopy

end
