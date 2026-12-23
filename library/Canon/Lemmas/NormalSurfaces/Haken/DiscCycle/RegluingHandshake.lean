/-
Sums along the curves that bound the copies.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingChords
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceChain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Finite.Lattice

/-!
# Counting along the rims of the copies

Take values on the intervals, one on each chord, whose changes across the changes of the
tetrahedron at the points are those of a function that does not see the change of the face.  In a
finite union of components of the copies every interval has two ends: middles and the crossings of
inner traces come in pairs and the ends at points cancel, so the values at the crossings of the
bounding curves with the sides between arcs and points cancel.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.prod_copyEnds_eq_one`: the sum along the rims.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The products of neighbours between two numbers leave the two ends. -/
theorem prod_Ico_mul_succ {H : Type*} [CommGroup H] (hH : ∀ a : H, a * a = 1) (f : ℕ → H)
    (a b : ℕ) : ∏ j ∈ Finset.Ico (min a b) (max a b), f j * f (j + 1) = f a * f b := by
  wlog hab : a ≤ b generalizing a b
  · rw [min_comm, max_comm, mul_comm (f a), this b a (le_of_not_ge hab)]
  rw [min_eq_left hab, max_eq_right hab]
  induction b, hab using Nat.le_induction with
  | base => simp [hH]
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih, ← mul_assoc, mul_assoc (f a), hH, mul_one]

namespace Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u) {H : Type} [CommGroup H]

open scoped Classical in
/-- A value of the intervals in a set of regions of the copies. -/
private noncomputable def valueIn (f : Bool × CellFlag x × ℕ → H) (K : Set (CellFlag x × ℕ))
    (r : CellFlag x × ℕ) : H :=
  if r ∈ K then f (true, r) else 1

section

variable (hH : ∀ a : H, a * a = 1) {f : Bool × CellFlag x × ℕ → H}
  (hf : ∀ a b, R.Link a b → f a = f b) {K : Set (CellFlag x × ℕ)}
  (hmem : ∀ r ∈ K, R.mem true r = true)
  (hKp : ∀ r s, N.EndStep r s ∨ N.SideStep r s ∨ N.SheetStep r s → (r ∈ K ↔ s ∈ K))
  (Ψ : Finset (CellFlag x)) (hΨ : ∀ r ∈ K, r.1 ∈ Ψ)
include hH hmem hKp hΨ

include hf in
/-- The middles in the set cancel. -/
private theorem prod_valueIn_arc : ∏ φ ∈ Ψ, valueIn f K (φ, flagHeight N.arc φ) = 1 := by
  classical
  rw [← Finset.prod_filter_of_ne (p := fun φ => (φ, flagHeight N.arc φ) ∈ K)
    (f := fun φ => valueIn f K (φ, flagHeight N.arc φ))
    fun φ _ h => by_contra fun h' => h (by rw [valueIn, if_neg h'])]
  have hc : ∀ φ, ((φ, flagHeight N.arc φ) ∈ K ↔
      (φ.endFlip, flagHeight N.arc φ.endFlip) ∈ K) := fun φ => by
    rw [(N.flagHeight_piece_endFlip φ).2]
    exact hKp _ _ (Or.inl ⟨(surrounds_self φ N.piece N.arc).2, rfl⟩)
  refine Finset.prod_involution (fun φ _ => φ.endFlip) (fun φ hφ => ?_)
    (fun φ _ _ => (g.isFlagSurface hx).ne₀ φ) (fun φ hφ => ?_)
    fun φ _ => (g.isFlagSurface hx).invol₀ φ
  · have h := (Finset.mem_filter.1 hφ).2
    rw [valueIn, valueIn, if_pos h, if_pos ((hc φ).1 h), (N.flagHeight_piece_endFlip φ).2,
      hf (true, φ, flagHeight N.arc φ) (true, φ.endFlip, flagHeight N.arc φ)
        (Or.inr (Or.inl ⟨rfl, rfl, hmem _ h⟩)), hH]
  · have h := (hc φ).1 (Finset.mem_filter.1 hφ).2
    exact Finset.mem_filter.2 ⟨hΨ (_, _) h, h⟩

/-- The points in the set cancel. -/
private theorem prod_valueIn_point {F : R.Node → H} (hF : ∀ n, F (R.sidePerm n) = F n)
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n)) :
    ∏ φ ∈ Ψ, valueIn f K (φ, flagHeight N.point φ) = 1 := by
  classical
  let Fh : CellFlag x → H := fun φ =>
    if h : R.mem true (φ, flagHeight N.point φ) = true then F ⟨(true, φ), h⟩ else 1
  rw [← Finset.prod_filter_of_ne (p := fun φ => (φ, flagHeight N.point φ) ∈ K)
    (f := fun φ => valueIn f K (φ, flagHeight N.point φ))
    fun φ _ h => by_contra fun h' => h (by rw [valueIn, if_neg h'])]
  have hsd : ∀ φ, ((φ, flagHeight N.point φ) ∈ K ↔
      (φ.sideFlip, flagHeight N.point φ.sideFlip) ∈ K) := fun φ => by
    rw [(N.flagHeight_piece_sideFlip φ).2]
    exact hKp _ _ (Or.inr (Or.inl ⟨(surrounds_self φ N.piece N.point).2, rfl⟩))
  have hst : ∀ φ, ((φ, flagHeight N.point φ) ∈ K ↔
      (g.sheetFlip hx φ, flagHeight N.point (g.sheetFlip hx φ)) ∈ K) := fun φ => by
    rw [(N.flagHeight_arc_sheetFlip φ).2]
    exact hKp _ _ (Or.inr (Or.inr ⟨(surrounds_self φ N.arc N.point).2, rfl⟩))
  have h₁ : ∏ φ ∈ Ψ.filter (fun φ => (φ, flagHeight N.point φ) ∈ K), Fh φ = 1 := by
    refine Finset.prod_involution (fun φ _ => φ.sideFlip) (fun φ hφ => ?_)
      (fun φ _ _ => (g.isFlagSurface hx).ne₁ φ) (fun φ hφ => ?_)
      fun φ _ => φ.sideFlip_sideFlip
    · have h := (Finset.mem_filter.1 hφ).2
      simp only [Fh, dif_pos (hmem _ h), dif_pos (hmem _ ((hsd φ).1 h))]
      have e : F ⟨(true, φ.sideFlip), hmem _ ((hsd φ).1 h)⟩ = F ⟨(true, φ), hmem _ h⟩ :=
        hF ⟨(true, φ), hmem _ h⟩
      rw [e, hH]
    · have h := (hsd φ).1 (Finset.mem_filter.1 hφ).2
      exact Finset.mem_filter.2 ⟨hΨ (_, _) h, h⟩
  have h₂ : ∏ φ ∈ Ψ.filter (fun φ => (φ, flagHeight N.point φ) ∈ K),
      valueIn f K (φ, flagHeight N.point φ) * Fh φ = 1 := by
    refine Finset.prod_involution (fun φ _ => g.sheetFlip hx φ) (fun φ hφ => ?_)
      (fun φ _ _ => (g.isFlagSurface hx).ne₂ φ) (fun φ hφ => ?_)
      fun φ _ => g.sheetFlip_sheetFlip hx φ
    · have h := (Finset.mem_filter.1 hφ).2
      simp only [valueIn, Fh, if_pos h, if_pos ((hst φ).1 h), dif_pos (hmem _ h),
        dif_pos (hmem _ ((hst φ).1 h))]
      have e : f (true, φ, flagHeight N.point φ) *
            f (true, g.sheetFlip hx φ, flagHeight N.point (g.sheetFlip hx φ)) =
          F ⟨(true, φ), hmem _ h⟩ * F ⟨(true, g.sheetFlip hx φ), hmem _ ((hst φ).1 h)⟩ :=
        hnode ⟨(true, φ), hmem _ h⟩
      rw [mul_mul_mul_comm, e, hH]
    · have h := (hst φ).1 (Finset.mem_filter.1 hφ).2
      exact Finset.mem_filter.2 ⟨hΨ (_, _) h, h⟩
  rwa [Finset.prod_mul_distrib, h₁, mul_one] at h₂

end

open scoped Classical in
/-- A crossing of a trace with a side between an arc and a point leaves its present side. -/
private theorem valueIn_mul_succ (hH : ∀ a : H, a * a = 1) {f : Bool × CellFlag x × ℕ → H}
    (hf : ∀ a b, R.Link a b → f a = f b) {K : Set (CellFlag x × ℕ)}
    (hmem : ∀ r ∈ K, R.mem true r = true)
    (hKc : ∀ r s, R.componentSetoid true r s → (r ∈ K ↔ s ∈ K)) (S : Finset (CellFlag x × ℕ))
    (hS : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem true) p →
      (traceSide p (presentSide (R.mem true) p) ∈ K ↔ p ∈ S))
    {φ : CellFlag x} {j : ℕ} (hc : CrossesSide φ N.arc N.point j) :
    valueIn f K (φ, j) * valueIn f K (φ, j + 1) =
      if jumpsIn (R.mem true) (φ, j) ∧ (φ, j) ∈ S then
        f (true, traceSide (φ, j) (presentSide (R.mem true) (φ, j))) else 1 := by
  have ht : N.IsTrace φ j := isTrace_of_crossesSide (a := 1) (b := 2) hc
  have hpair : ∀ i, valueIn f K (traceSide (φ, j) i) * valueIn f K (traceSide (φ, j) !i) =
      valueIn f K (φ, j) * valueIn f K (φ, j + 1) := fun i => by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> cases i <;>
      simp [traceSide, h, mul_comm]
  by_cases hj : jumpsIn (R.mem true) (φ, j)
  · obtain ⟨hp₁, hp₀⟩ := hj.mem_presentSide
    rw [← hpair (presentSide (R.mem true) (φ, j))]
    have h0 : valueIn f K (traceSide (φ, j) !presentSide (R.mem true) (φ, j)) = 1 :=
      if_neg fun h => by simp [hmem _ h] at hp₀
    rw [h0, mul_one]
    simp only [valueIn, hS (φ, j) ht hj, hj, true_and]
  · rw [if_neg fun h => hj h.1]
    have hc' : R.componentSetoid true (φ, j) (φ, j + 1) := by
      refine .rel _ _ (Or.inr ⟨(φ, j), decide (j % 2 = 1), ht, hj, ?_, ?_⟩) <;>
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [traceSide, h]
    by_cases h : (φ, j) ∈ K
    · rw [valueIn, valueIn, if_pos h, if_pos ((hKc _ _ hc').1 h),
        hf (true, φ, j) (true, φ, j + 1)
          (Or.inl ⟨rfl, hc, hmem _ h, hmem _ ((hKc _ _ hc').1 h)⟩), hH]
    · rw [valueIn, valueIn, if_neg h, if_neg (mt (hKc _ _ hc').2 h), one_mul]

open scoped Classical in
/-- **The values along the rims of finitely many copies cancel.** -/
theorem prod_copyEnds_eq_one (hR : R.IsTight) (hH : ∀ a : H, a * a = 1)
    {f : Bool × CellFlag x × ℕ → H} (hf : ∀ a b, R.Link a b → f a = f b) {F : R.Node → H}
    (hF : ∀ n, F (R.sidePerm n) = F n)
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n))
    (S : Finset (CellFlag x × ℕ)) (hS : ∀ p ∈ S, ∀ q, N.TraceStep p q → q ∈ S) :
    ∏ p ∈ S.filter (fun p => CrossesSide p.1 N.arc N.point p.2 ∧ jumpsIn (R.mem true) p),
      f (true, traceSide p (presentSide (R.mem true) p)) = 1 := by
  have hclosed : ∀ p q, N.traceSetoid p q → (p ∈ S ↔ q ∈ S) := fun p q h =>
    mem_iff_of_traceSetoid (J := (S : Set (CellFlag x × ℕ))) (fun p q hpq hp => hS p hp q hpq) h
  -- the components of the copies at the ends in the set
  let K : Set (CellFlag x × ℕ) := {r | ∃ p ∈ S, N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem true) p ∧
    R.componentSetoid true (traceSide p (presentSide (R.mem true) p)) r}
  have hK : K.Finite := by
    have hfin : ∀ p ∈ {p | p ∈ S ∧ N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem true) p},
        {r | R.componentSetoid true (traceSide p (presentSide (R.mem true) p)) r}.Finite :=
      fun p ⟨_, ht, hj⟩ => hR.copy_finite (traceSide p (presentSide (R.mem true) p))
        (N.isRegion_traceSide ht (presentSide (R.mem true) p)) hj.mem_presentSide.1
    refine (Set.Finite.biUnion (S.finite_toSet.subset fun p hp => hp.1) hfin).subset ?_
    rintro r ⟨p, hp, ht, hj, h⟩
    exact Set.mem_biUnion (x := p) ⟨hp, ht, hj⟩ h
  have hmem : ∀ r ∈ K, R.mem true r = true := fun r ⟨p, _, _, hj, h⟩ =>
    (R.mem_eq_of_component h).symm.trans hj.mem_presentSide.1
  have hKc : ∀ r s, R.componentSetoid true r s → (r ∈ K ↔ s ∈ K) := fun r s h =>
    ⟨fun ⟨p, a, b, c, d⟩ => ⟨p, a, b, c, Setoid.trans' _ d h⟩,
      fun ⟨p, a, b, c, d⟩ => ⟨p, a, b, c, Setoid.trans' _ d (Setoid.symm' _ h)⟩⟩
  have hKp : ∀ r s, N.EndStep r s ∨ N.SideStep r s ∨ N.SheetStep r s → (r ∈ K ↔ s ∈ K) :=
    fun r s h => hKc r s (.rel _ _ (Or.inl (.rel _ _ h)))
  have hSK : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem true) p →
      (traceSide p (presentSide (R.mem true) p) ∈ K ↔ p ∈ S) := fun p ht hj =>
    ⟨fun ⟨q, hq, hq', hj', h⟩ => (hclosed q p (hR.copy_boundary q p hq' ht hj' hj h)).1 hq,
      fun h => ⟨p, h, ht, hj, Setoid.refl' _ _⟩⟩
  let Ψ := (hK.image Prod.fst).toFinset
  have hΨ : ∀ r ∈ K, r.1 ∈ Ψ := fun r h => (Set.Finite.mem_toFinset _).2 ⟨r, h, rfl⟩
  have hcross : ∀ φ j, j ∈ Finset.Ico (min (flagHeight N.arc φ) (flagHeight N.point φ))
      (max (flagHeight N.arc φ) (flagHeight N.point φ)) ↔ CrossesSide φ N.arc N.point j :=
    fun φ j => by simp only [Finset.mem_Ico, CrossesSide]; omega
  have hsum : ∏ a ∈ Ψ.sigma (fun φ => Finset.Ico
      (min (flagHeight N.arc φ) (flagHeight N.point φ))
      (max (flagHeight N.arc φ) (flagHeight N.point φ))),
      valueIn f K (a.1, a.2) * valueIn f K (a.1, a.2 + 1) = 1 := by
    rw [Finset.prod_sigma, Finset.prod_congr rfl fun φ _ =>
      prod_Ico_mul_succ hH (fun v => valueIn f K (φ, v)) _ _, Finset.prod_mul_distrib,
      R.prod_valueIn_arc hH hf hmem hKp Ψ hΨ, R.prod_valueIn_point hH hmem hKp Ψ hΨ hF hnode,
      one_mul]
  refine Eq.trans (Eq.symm ?_) hsum
  -- only the ends in the set are left
  refine Finset.prod_bij_ne_one (fun a _ _ => (a.1, a.2)) (fun a ha h => ?_)
    (fun a _ _ b _ _ h => Sigma.ext (Prod.ext_iff.1 h).1 (heq_of_eq (Prod.ext_iff.1 h).2))
    (fun p hp h => ?_) fun a ha h => ?_
  · have hc := (hcross a.1 a.2).1 (Finset.mem_sigma.1 ha).2
    rw [R.valueIn_mul_succ hH hf hmem hKc S hSK hc] at h
    split_ifs at h with h'
    · exact Finset.mem_filter.2 ⟨h'.2, hc, h'.1⟩
    · exact absurd rfl h
  · obtain ⟨hpS, hc, hj⟩ := Finset.mem_filter.1 hp
    have hin := (hSK p (isTrace_of_crossesSide (a := 1) (b := 2) hc) hj).2 hpS
    refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨hΨ (traceSide p (presentSide (R.mem true) p)) hin,
      (hcross _ _).2 hc⟩, ?_, rfl⟩
    rwa [R.valueIn_mul_succ hH hf hmem hKc S hSK hc, if_pos ⟨hj, hpS⟩]
  · have hc := (hcross a.1 a.2).1 (Finset.mem_sigma.1 ha).2
    rw [R.valueIn_mul_succ hH hf hmem hKc S hSK hc] at h ⊢
    split_ifs at h ⊢ with h'
    exacts [rfl, absurd rfl h]

end Naming.Regluing

end NormalSurfaces.Haken
