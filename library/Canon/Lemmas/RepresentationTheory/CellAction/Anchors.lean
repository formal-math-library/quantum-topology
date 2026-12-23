import Canon.Lemmas.RepresentationTheory.CellAction.Links

/-!
# Anchors of twisted complexes

A complex of modules over the polynomial ring of the weights has an anchor at the vertex `v` of
level `-(a + b + depth v)` if the cohomology of its cell functor at `v` is non-zero in internal
degree `a` and homological degree `b`. For the cone of `X → B_t ⊗ X`,
`m ↦ root ⊗ m + 1 ⊗ root * m`, this file proves the rules of anchors: `TwistCone.anchor_self`,
`anchor_other` and `anchor_persist`.
-/

open MvPolynomial

namespace CellAction

variable {k S V : Type} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {𝒞 : Cells Ω V}

/-- A complex of graded modules over the polynomial ring, with pieces indexed by internal and
homological degree; the weights have degree two. -/
structure CellComplex (k : Type) [Field k] (S : Type) (M : Type) [AddCommGroup M]
    [Module (MvPolynomial S k) M] where
  piece : ℤ → ℤ → AddSubgroup M
  d : M →ₗ[MvPolynomial S k] M
  d_mem : ∀ {a b m}, m ∈ piece a b → d m ∈ piece a (b + 1)
  smul_mem : ∀ b, IsGradedFamily (k := k) (S := S) fun a => piece a b

variable {M L N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup L]
  [Module (MvPolynomial S k) L] [AddCommGroup N] [Module (MvPolynomial S k) N]

namespace CellComplex

omit [NeZero (2 : k)] in
omit [DecidableEq S] in
theorem root_smul_mem (X' : CellComplex k S M) (t : S) {a b : ℤ} {m : M}
    (hm : m ∈ X'.piece a b) : Ω.root t • m ∈ X'.piece (a + 2) b :=
  X'.smul_mem b (Ω.isHomogeneous_root t) hm

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem C_smul_mem (X' : CellComplex k S M) (c : k) {a b : ℤ} {m : M}
    (hm : m ∈ X'.piece a b) : (C c : MvPolynomial S k) • m ∈ X'.piece a b := by
  simpa using X'.smul_mem b (isHomogeneous_C S c) hm

variable (𝒞) in
/-- A cycle of the cell functor at `v`. -/
structure IsCycle (X' : CellComplex k S M) (v : V) (a b : ℤ) (m : M) : Prop where
  mem : m ∈ X'.piece a b
  sol : 𝒞.IsSolution v m
  d_negligible : 𝒞.Negligible v (X'.d m)

variable (𝒞) in
/-- A boundary of the cell functor at `v`. -/
def IsBoundary (X' : CellComplex k S M) (v : V) (a b : ℤ) (m : M) : Prop :=
  ∃ n ∈ X'.piece a (b - 1), 𝒞.IsSolution v n ∧ 𝒞.Negligible v (m - X'.d n)

variable {X' : CellComplex k S M} {v : V} {a b : ℤ} {m m' : M}

theorem IsCycle.zero : IsCycle 𝒞 X' v a b 0 :=
  ⟨zero_mem _, Cells.IsSolution.zero, by rw [map_zero]; exact Cells.Negligible.zero⟩

theorem IsCycle.add (h : IsCycle 𝒞 X' v a b m) (h' : IsCycle 𝒞 X' v a b m') :
    IsCycle 𝒞 X' v a b (m + m') :=
  ⟨add_mem h.mem h'.mem, h.sol.add h'.sol, by rw [map_add]; exact h.d_negligible.add h'.d_negligible⟩

theorem IsCycle.neg (h : IsCycle 𝒞 X' v a b m) : IsCycle 𝒞 X' v a b (-m) :=
  ⟨neg_mem h.mem, h.sol.neg, by rw [map_neg]; exact h.d_negligible.neg⟩

theorem IsCycle.smul (h : IsCycle 𝒞 X' v a b m) (c : k) :
    IsCycle 𝒞 X' v a b ((C c : MvPolynomial S k) • m) :=
  ⟨X'.C_smul_mem c h.mem, h.sol.smul _, by rw [map_smul]; exact h.d_negligible.smul _⟩

theorem IsBoundary.of_negligible (h : 𝒞.Negligible v m) : IsBoundary 𝒞 X' v a b m :=
  ⟨0, zero_mem _, Cells.IsSolution.zero, by rwa [map_zero, sub_zero]⟩

theorem IsBoundary.zero : IsBoundary 𝒞 X' v a b 0 := of_negligible Cells.Negligible.zero

theorem IsBoundary.add (h : IsBoundary 𝒞 X' v a b m) (h' : IsBoundary 𝒞 X' v a b m') :
    IsBoundary 𝒞 X' v a b (m + m') := by
  obtain ⟨n, hn, hns, hnm⟩ := h
  obtain ⟨n', hn', hns', hnm'⟩ := h'
  exact ⟨n + n', add_mem hn hn', hns.add hns', by
    rw [map_add, add_sub_add_comm]; exact hnm.add hnm'⟩

theorem IsBoundary.smul (h : IsBoundary 𝒞 X' v a b m) (c : k) :
    IsBoundary 𝒞 X' v a b ((C c : MvPolynomial S k) • m) := by
  obtain ⟨n, hn, hns, hnm⟩ := h
  exact ⟨_, X'.C_smul_mem c hn, hns.smul _, by
    rw [map_smul, ← smul_sub]; exact hnm.smul _⟩

theorem IsBoundary.neg (h : IsBoundary 𝒞 X' v a b m) : IsBoundary 𝒞 X' v a b (-m) := by
  have := h.smul (-1)
  rwa [map_neg, map_one, neg_smul, one_smul] at this

variable (𝒞) in
/-- The cell functor at `v` has cohomology at level `l`. -/
def Anchor (X' : CellComplex k S M) (v : V) (l : ℤ) : Prop :=
  ∃ a b m, a + b + 𝒞.depth v = -l ∧ IsCycle 𝒞 X' v a b m ∧ ¬IsBoundary 𝒞 X' v a b m

end CellComplex

open CellComplex

/-- `Y` is the cone of the map `m ↦ c • (u (root • m) + root • u m)` from `X'` to a twist `N` of
`X'` at `t`: `j` includes `N`, `ι` includes `X'` in one higher internal and one lower homological
degree, and `r`, `q` are the projections. -/
structure TwistCone (Ω : Weights k S) (X' : CellComplex k S M) (Y : CellComplex k S L) (t : S)
    (N : Type) [AddCommGroup N] [Module (MvPolynomial S k) N] where
  u : M →+ N
  isTwist : Ω.IsTwist t u
  dN : N →ₗ[MvPolynomial S k] N
  dN_u : ∀ m, dN (u m) = u (X'.d m)
  j : N →ₗ[MvPolynomial S k] L
  ι : M →ₗ[MvPolynomial S k] L
  r : L →ₗ[MvPolynomial S k] N
  q : L →ₗ[MvPolynomial S k] M
  decomp : ∀ e, j (r e) + ι (q e) = e
  r_j : ∀ n, r (j n) = n
  q_j : ∀ n, q (j n) = 0
  r_ι : ∀ m, r (ι m) = 0
  q_ι : ∀ m, q (ι m) = m
  d_j : ∀ n, Y.d (j n) = j (dN n)
  c : k
  c_ne_zero : c ≠ 0
  d_ι : ∀ m, Y.d (ι m) =
    j ((C c : MvPolynomial S k) • (u (Ω.root t • m) + Ω.root t • u m)) - ι (X'.d m)
  u_mem : ∀ {a b m}, m ∈ X'.piece a b → j (u m) ∈ Y.piece (a - 1) b
  ι_mem : ∀ {a b m}, m ∈ X'.piece a b → ι m ∈ Y.piece (a + 1) (b - 1)
  q_mem : ∀ {a b e}, e ∈ Y.piece a b → q e ∈ X'.piece (a - 1) (b + 1)
  fst_mem : ∀ {a b e}, e ∈ Y.piece a b → isTwist.fst (r e) ∈ X'.piece (a + 1) b
  snd_mem : ∀ {a b e}, e ∈ Y.piece a b → isTwist.snd (r e) ∈ X'.piece (a - 1) b

namespace TwistCone

variable {X' : CellComplex k S M} {Y : CellComplex k S L} {t : S} {v : V}
  (K : TwistCone Ω X' Y t N) (Λ : Links 𝒞)

/-- The map `m ↦ c • (u (root • m) + root • u m)` of the cone. -/
noncomputable def unit : M →ₗ[MvPolynomial S k] N :=
  (C K.c : MvPolynomial S k) • Ω.toLinear K.u K.isTwist.invLinear

theorem unit_apply (m : M) :
    K.unit m = (C K.c : MvPolynomial S k) • (K.u (Ω.root t • m) + Ω.root t • K.u m) :=
  rfl

theorem r_d (e : L) : K.r (Y.d e) = K.dN (K.r e) + K.unit (K.q e) := by
  conv_lhs => rw [← K.decomp e]
  rw [map_add, map_add, K.d_j, K.d_ι, map_sub, K.r_j, K.r_j, K.r_ι, sub_zero, unit_apply]

omit [NeZero (2 : k)] in
theorem q_d (e : L) : K.q (Y.d e) = -X'.d (K.q e) := by
  conv_lhs => rw [← K.decomp e]
  rw [map_add, map_add, K.d_j, K.d_ι, map_sub, K.q_j, K.q_j, K.q_ι, zero_add, zero_sub]

theorem dN_unit (m : M) : K.dN (K.unit m) = K.unit (X'.d m) := by
  simp [unit_apply, K.dN_u, map_smul]

theorem negligible_of_parts {e : L} (hr : 𝒞.Negligible v (K.r e))
    (hq : 𝒞.Negligible v (K.q e)) : 𝒞.Negligible v e := by
  rw [← K.decomp e]
  exact (hr.map K.j).add (hq.map K.ι)

theorem transport_dN {w : V} (n : N) :
    Λ.transport K.isTwist v w (K.dN n) = X'.d (Λ.transport K.isTwist v w n) :=
  Λ.transport_map K.isTwist K.isTwist X'.d K.dN K.dN_u n

theorem transport_unit {w : V} (hw : w ∈ Λ.targets v t) (m : M) :
    Λ.transport K.isTwist v w (K.unit m) =
      (C K.c : MvPolynomial S k) • Λ.unitCoeff v w • m := by
  rw [unit_apply, Λ.transport_smul _ (Ω.refl_C t K.c), Λ.transport_unit K.isTwist hw]

theorem coord_unit (m : M) :
    K.isTwist.fst (K.unit m) = (C K.c : MvPolynomial S k) • Ω.root t • m ∧
      K.isTwist.snd (K.unit m) = (C K.c : MvPolynomial S k) • m := by
  obtain ⟨h1, h2⟩ := K.isTwist.coord_smul (Ω.refl_C t K.c)
    (K.u (Ω.root t • m) + Ω.root t • K.u m)
  obtain ⟨h3, h4⟩ := K.isTwist.coord_pair (Ω.root t • m) m
  rw [unit_apply, h1, h2, h3, h4]
  exact ⟨rfl, rfl⟩

theorem transport_mem {w : V} (hw : w ∈ Λ.targets v t) {a b : ℤ} {e : L}
    (he : e ∈ Y.piece a b) :
    Λ.transport K.isTwist v w (K.r e) ∈ X'.piece (a + 𝒞.depth v - 𝒞.depth w) b :=
  Λ.coeff_mem hw (X'.smul_mem b) (K.fst_mem he) (K.snd_mem he)

theorem transportInvSum_mem {a b : ℤ} {f : V → M}
    (hf : ∀ w ∈ Λ.targets v t, f w ∈ X'.piece (a + 𝒞.depth v - 𝒞.depth w) b) :
    K.j (Λ.transportInvSum K.isTwist v f) ∈ Y.piece a b := by
  rw [Links.transportInvSum, map_sum]
  refine sum_mem fun w hw => ?_
  obtain ⟨h1, h2⟩ := Λ.inv_mem hw (X'.smul_mem b) (hf w hw)
  have h1' := K.u_mem h1
  have h2' := Y.root_smul_mem (Ω := Ω) t (K.u_mem h2)
  rw [show a + 1 - 1 = a by ring] at h1'
  rw [show a - 1 - 1 + 2 = a by ring] at h2'
  simpa [Links.transportInv] using add_mem h1' h2'

/-! ### The twist at the letter of the vertex -/

theorem isCycle_ju (ht : 𝒞.π v = t) {a b : ℤ} {m : M} (hm : IsCycle 𝒞 X' v a b m) :
    IsCycle 𝒞 Y v (a - 1) b (K.j (K.u m)) := by
  subst ht
  refine ⟨K.u_mem hm.mem, (Cells.isSolution_u K.isTwist hm.sol).map K.j, ?_⟩
  rw [K.d_j, K.dN_u]
  exact (Cells.negligible_u K.isTwist hm.d_negligible).map K.j

theorem isBoundary_ju (ht : 𝒞.π v = t) {a b : ℤ} {m : M} :
    IsBoundary 𝒞 Y v (a - 1) b (K.j (K.u m)) ↔ IsBoundary 𝒞 X' v a b m := by
  subst ht
  constructor
  · rintro ⟨n, hn, hns, hnm⟩
    have hr := hns.map K.r
    rw [← K.isTwist.fst_add_snd (K.r n)] at hr
    obtain ⟨hxs, hys⟩ := Cells.solution_self K.isTwist hr
    set x := K.isTwist.fst (K.r n) with hxdef
    set y := K.isTwist.snd (K.r n) with hydef
    refine ⟨x - Ω.root (𝒞.π v) • y, ?_, hxs.sub (hys.smul _), ?_⟩
    · have h1 := X'.root_smul_mem (Ω := Ω) (𝒞.π v) (K.snd_mem hn)
      have h0 := K.fst_mem hn
      rw [show a - 1 - 1 + 2 = a by ring] at h1
      rw [show a - 1 + 1 = a by ring] at h0
      exact sub_mem h0 h1
    · have h1 := hnm.map K.r
      rw [map_sub, K.r_j, K.r_d, ← K.isTwist.fst_add_snd (K.r n), ← hxdef, ← hydef,
        ← K.isTwist.fst_add_snd (K.unit _), (K.coord_unit _).1, (K.coord_unit _).2, map_add,
        map_smul, K.dN_u, K.dN_u] at h1
      obtain ⟨e1, e2⟩ := Cells.negligible_of_self (h := K.isTwist)
        (x := m - X'.d x - (C K.c : MvPolynomial S k) • Ω.root (𝒞.π v) • K.q n)
        (y := -X'.d y - (C K.c : MvPolynomial S k) • K.q n) (by
          convert h1 using 1
          simp only [map_sub, map_neg, smul_sub, smul_neg]
          abel)
      rw [map_sub, map_smul]
      convert e1.sub (e2.smul (Ω.root (𝒞.π v))) using 1
      module
  · rintro ⟨n, hn, hns, hnm⟩
    refine ⟨K.j (K.u n), K.u_mem hn, (Cells.isSolution_u K.isTwist hns).map K.j, ?_⟩
    rw [K.d_j, K.dN_u, ← map_sub, ← map_sub]
    exact (Cells.negligible_u K.isTwist hnm).map K.j

/-- Every cycle of the cone at a vertex of the letter of the twist is, up to a boundary, the
image of a cycle. -/
theorem exists_isBoundary_sub_ju (ht : 𝒞.π v = t) {a b : ℤ} {e : L}
    (he : IsCycle 𝒞 Y v a b e) :
    ∃ m, IsCycle 𝒞 X' v (a + 1) b m ∧ IsBoundary 𝒞 Y v a b (e - K.j (K.u m)) := by
  subst ht
  obtain ⟨he, hsol, hd⟩ := he
  have hr := hsol.map K.r
  rw [← K.isTwist.fst_add_snd (K.r e)] at hr
  obtain ⟨hxs, hys⟩ := Cells.solution_self K.isTwist hr
  set x := K.isTwist.fst (K.r e) with hxdef
  set y := K.isTwist.snd (K.r e) with hydef
  have hcoord : 𝒞.Negligible v (X'.d x + (C K.c : MvPolynomial S k) • Ω.root (𝒞.π v) • K.q e) ∧
      𝒞.Negligible v (X'.d y + (C K.c : MvPolynomial S k) • K.q e) := by
    refine Cells.negligible_of_self K.isTwist ?_
    have h1 := hd.map K.r
    rw [K.r_d, ← K.isTwist.fst_add_snd (K.r e), ← hxdef, ← hydef, map_add, map_smul, K.dN_u,
      K.dN_u, ← K.isTwist.fst_add_snd (K.unit _), (K.coord_unit _).1, (K.coord_unit _).2] at h1
    rwa [map_add, map_add, smul_add, add_add_add_comm]
  refine ⟨x - Ω.root (𝒞.π v) • y, ⟨?_, hxs.sub (hys.smul _), ?_⟩, ?_⟩
  · have h1 := X'.root_smul_mem (Ω := Ω) (𝒞.π v) (K.snd_mem he)
    rw [show a - 1 + 2 = a + 1 by ring] at h1
    exact sub_mem (K.fst_mem he) h1
  · have h1 := hcoord.1.sub (hcoord.2.smul (Ω.root (𝒞.π v)))
    rw [map_sub, map_smul]
    convert h1 using 1
    module
  · refine ⟨K.ι ((C K.c⁻¹ : MvPolynomial S k) • y), ?_, (hys.smul _).map K.ι, ?_⟩
    · have h2 := K.ι_mem (X'.C_smul_mem K.c⁻¹ (K.snd_mem he))
      rwa [show a - 1 + 1 = a by ring, ← hydef] at h2
    · refine K.negligible_of_parts ?_ ?_
      · have hcc : (C K.c : MvPolynomial S k) * C K.c⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ K.c_ne_zero, map_one]
        have hu : K.unit ((C K.c⁻¹ : MvPolynomial S k) • y) =
            K.u (Ω.root (𝒞.π v) • y) + Ω.root (𝒞.π v) • K.u y := by
          rw [← K.isTwist.fst_add_snd (K.unit _), (K.coord_unit _).1, (K.coord_unit _).2,
            smul_smul, smul_smul, mul_right_comm, hcc, one_mul, smul_smul, hcc, one_smul]
        rw [map_sub, map_sub, K.r_d, K.r_ι, map_zero, zero_add, K.q_ι, K.r_j, hu, map_sub,
          ← K.isTwist.fst_add_snd (K.r e), ← hxdef, ← hydef]
        convert Cells.Negligible.zero using 1
        abel
      · rw [map_sub, map_sub, K.q_d, K.q_ι, K.q_j, sub_zero, map_smul, sub_neg_eq_add]
        have h1 := hcoord.2.smul (C K.c⁻¹ : MvPolynomial S k)
        rw [smul_add, smul_smul, ← map_mul, inv_mul_cancel₀ K.c_ne_zero, map_one, one_smul,
          add_comm] at h1
        exact h1

include K in
/-- The twist at the letter of a vertex raises the level of its anchors by one. -/
theorem anchor_self (ht : 𝒞.π v = t) (l : ℤ) :
    Anchor 𝒞 Y v (l + 1) ↔ Anchor 𝒞 X' v l := by
  constructor
  · rintro ⟨a, b, e, hl, he, hnb⟩
    obtain ⟨m, hm, hb⟩ := K.exists_isBoundary_sub_ju ht he
    refine ⟨a + 1, b, m, by omega, hm, fun hm' => hnb ?_⟩
    have h1 := (K.isBoundary_ju ht).2 hm'
    rw [show a + 1 - 1 = a by ring] at h1
    simpa using hb.add h1
  · rintro ⟨a, b, m, hl, hm, hnb⟩
    exact ⟨a - 1, b, _, by omega, K.isCycle_ju ht hm, fun h => hnb ((K.isBoundary_ju ht).1 h)⟩

/-! ### The twist at another letter -/

theorem unitCoeff_smul_mem {w : V} (hw : w ∈ Λ.targets v t) {a b : ℤ} {m : M}
    (hm : m ∈ X'.piece a b) :
    Λ.unitCoeff v w • m ∈ X'.piece (a + 1 + 𝒞.depth v - 𝒞.depth w) b := by
  rw [Links.unitCoeff, add_smul, mul_smul, Λ.π_eq hw]
  exact Λ.coeff_mem hw (X'.smul_mem b) (by
    rw [show a + 1 + 1 = a + 2 by ring]; exact X'.root_smul_mem t hm) (by simpa using hm)

include K in
theorem isSolution_unitCoeff {w : V} (hw : w ∈ Λ.targets v t) {m : M}
    (hm : 𝒞.IsSolution v m) : 𝒞.IsSolution w (Λ.unitCoeff v w • m) := by
  rw [← Λ.transport_unit K.isTwist hw]
  exact Λ.isSolution_transport' K.isTwist hw (hm.map (Ω.toLinear K.u K.isTwist.invLinear))

include K in
theorem negligible_unitCoeff {w : V} (hw : w ∈ Λ.targets v t) {m : M}
    (hs : 𝒞.IsSolution v m) (hm : 𝒞.Negligible v m) :
    𝒞.Negligible w (Λ.unitCoeff v w • m) := by
  rw [← Λ.transport_unit K.isTwist hw]
  exact (Λ.negligible_iff_transport K.isTwist (Λ.letter_ne hw)
    (hs.map (Ω.toLinear K.u K.isTwist.invLinear))).1
    (hm.map (Ω.toLinear K.u K.isTwist.invLinear)) w hw

include K in
theorem isCycle_unitCoeff {w : V} (hw : w ∈ Λ.targets v t) {a b : ℤ} {m : M}
    (hm : IsCycle 𝒞 X' v a b m) :
    IsCycle 𝒞 X' w (a + 1 + 𝒞.depth v - 𝒞.depth w) b (Λ.unitCoeff v w • m) := by
  refine ⟨unitCoeff_smul_mem Λ hw hm.mem, K.isSolution_unitCoeff Λ hw hm.sol, ?_⟩
  rw [map_smul]
  exact K.negligible_unitCoeff Λ hw (hm.sol.map X'.d) hm.d_negligible

include K in
theorem isBoundary_unitCoeff {w : V} (hw : w ∈ Λ.targets v t) {a b : ℤ} {m : M}
    (hms : 𝒞.IsSolution v m) (hm : IsBoundary 𝒞 X' v a b m) :
    IsBoundary 𝒞 X' w (a + 1 + 𝒞.depth v - 𝒞.depth w) b (Λ.unitCoeff v w • m) := by
  obtain ⟨n, hn, hns, hnm⟩ := hm
  refine ⟨_, unitCoeff_smul_mem Λ hw hn, K.isSolution_unitCoeff Λ hw hns, ?_⟩
  rw [map_smul, ← smul_sub]
  exact K.negligible_unitCoeff Λ hw (hms.sub (hns.map X'.d)) hnm

include K in
/-- An anchor of the cone comes from an anchor of the same level at a target, or from one at the
vertex whose images at the targets vanish. -/
theorem anchor_other' (hne : 𝒞.π v ≠ t) {l : ℤ} (hA : Anchor 𝒞 Y v l) :
    (∃ a b m, a + b + 𝒞.depth v = -l ∧ IsCycle 𝒞 X' v a b m ∧ ¬IsBoundary 𝒞 X' v a b m ∧
      ∀ w ∈ Λ.targets v t,
        IsBoundary 𝒞 X' w (a + 1 + 𝒞.depth v - 𝒞.depth w) b (Λ.unitCoeff v w • m)) ∨
      ∃ w ∈ Λ.targets v t, Anchor 𝒞 X' w l := by
  obtain ⟨a, b, e, hl, ⟨he, hsol, hd⟩, hnb⟩ := hA
  by_cases hz : IsBoundary 𝒞 X' v (a - 1) (b + 1) (K.q e)
  swap
  · refine Or.inl ⟨a - 1, b + 1, K.q e, by omega, ⟨K.q_mem he, hsol.map K.q, ?_⟩, hz,
      fun w hw => ?_⟩
    · have h1 := hd.map K.q
      rw [K.q_d] at h1
      simpa using h1.neg
    · refine ⟨(C (-K.c⁻¹) : MvPolynomial S k) • Λ.transport K.isTwist v w (K.r e),
        ?_, (Λ.isSolution_transport' K.isTwist hw (hsol.map K.r)).smul _, ?_⟩
      · rw [show a - 1 + 1 = a by ring, show b + 1 - 1 = b by ring]
        exact X'.C_smul_mem _ (K.transport_mem Λ hw he)
      · have h1 := (Λ.negligible_iff_transport K.isTwist hne
          (((hsol.map K.r).map K.dN).add ((hsol.map K.q).map K.unit))).1
          (K.r_d e ▸ hd.map K.r) w hw
        rw [map_add, K.transport_dN, K.transport_unit Λ hw] at h1
        have h2 := h1.smul (C K.c⁻¹ : MvPolynomial S k)
        rw [smul_add, smul_smul (C K.c⁻¹ : MvPolynomial S k) (C K.c), ← map_mul,
          inv_mul_cancel₀ K.c_ne_zero, map_one, one_smul] at h2
        rw [map_smul, map_neg, neg_smul, sub_neg_eq_add, add_comm]
        exact h2
  obtain ⟨z, hw, hws, hwm⟩ := hz
  rw [show b + 1 - 1 = b by ring] at hw
  have hιw : K.ι z ∈ Y.piece a (b - 1) := by
    have := K.ι_mem hw
    rwa [show a - 1 + 1 = a by ring] at this
  set e' := e + Y.d (K.ι z) with he'def
  have he' : e' ∈ Y.piece a b := by
    have := Y.d_mem hιw
    rw [show b - 1 + 1 = b by ring] at this
    exact add_mem he this
  have hqe' : 𝒞.Negligible v (K.q e') := by
    rw [he'def, map_add, K.q_d, K.q_ι, ← sub_eq_add_neg]; exact hwm
  have hsol' : 𝒞.IsSolution v e' := hsol.add ((hws.map K.ι).map Y.d)
  have hde : 𝒞.Negligible v (K.dN (K.r e) + K.unit (K.q e)) := K.r_d e ▸ hd.map K.r
  have hdn : 𝒞.Negligible v (K.dN (K.r e')) := by
    rw [he'def, map_add, K.r_d, K.r_ι, map_zero, zero_add, K.q_ι, map_add, K.dN_unit]
    convert hde.sub (hwm.map K.unit) using 1
    rw [map_sub]
    abel
  by_contra hno
  push Not at hno
  have hbd : ∀ w ∈ Λ.targets v t, ∃ n, n ∈ X'.piece (a + 𝒞.depth v - 𝒞.depth w) (b - 1) ∧
      𝒞.IsSolution w n ∧ 𝒞.Negligible w (Λ.transport K.isTwist v w (K.r e') - X'.d n) := by
    intro w hw
    by_contra hb
    refine hno.2 w hw ⟨a + 𝒞.depth v - 𝒞.depth w, b, Λ.transport K.isTwist v w (K.r e'),
      by omega, ⟨K.transport_mem Λ hw he', Λ.isSolution_transport' K.isTwist hw (hsol'.map K.r),
        ?_⟩, fun ⟨n, h1, h2, h3⟩ => hb ⟨n, h1, h2, h3⟩⟩
    rw [← K.transport_dN]
    exact (Λ.negligible_iff_transport K.isTwist hne ((hsol'.map K.r).map K.dN)).1 hdn w hw
  choose! f hf hfs hfm using hbd
  have hfs' := Λ.isSolution_transportInvSum K.isTwist hfs
  refine hnb ⟨K.j (Λ.transportInvSum K.isTwist v f) - K.ι z,
    sub_mem (K.transportInvSum_mem Λ hf) hιw, (hfs'.map K.j).sub (hws.map K.ι), ?_⟩
  rw [show e - Y.d (K.j (Λ.transportInvSum K.isTwist v f) - K.ι z) =
      e' - Y.d (K.j (Λ.transportInvSum K.isTwist v f)) by rw [he'def, map_sub]; abel]
  refine K.negligible_of_parts ?_ ?_
  · rw [map_sub, K.d_j, K.r_j,
      Λ.negligible_iff_transport K.isTwist hne ((hsol'.map K.r).sub (hfs'.map K.dN))]
    intro w hw
    rw [map_sub, K.transport_dN, Λ.transport_transportInvSum K.isTwist hw]
    exact hfm w hw
  · rw [map_sub, K.d_j, K.q_j, sub_zero]; exact hqe'

include K in
/-- An anchor of the cone comes from one at the vertex, or at a target, of the same level. -/
theorem anchor_other (hne : 𝒞.π v ≠ t) {l : ℤ} (hA : Anchor 𝒞 Y v l) :
    Anchor 𝒞 X' v l ∨ ∃ w ∈ Λ.targets v t, Anchor 𝒞 X' w l :=
  (K.anchor_other' Λ hne hA).imp_left fun ⟨a, b, m, hl, hm, hnb, _⟩ => ⟨a, b, m, hl, hm, hnb⟩

include K in
/-- An anchor persists at its vertex, or moves to a target one level lower, hence to the same
level of the cone. -/
theorem anchor_persist (hne : 𝒞.π v ≠ t) {l : ℤ} (hA : Anchor 𝒞 X' v l) :
    Anchor 𝒞 Y v l ∨ ∃ w ∈ Λ.targets v t, Anchor 𝒞 Y w l := by
  obtain ⟨a, b, m, hl, ⟨hm, hsol, hd⟩, hnb⟩ := hA
  have hdι : Y.d (K.ι m) ∈ Y.piece (a + 1) b := by
    have := Y.d_mem (K.ι_mem hm)
    rwa [show b - 1 + 1 = b by ring] at this
  have hrdι : K.r (Y.d (K.ι m)) = K.unit m := by
    rw [K.r_d, K.r_ι, map_zero, zero_add, K.q_ι]
  have hunit : 𝒞.IsSolution v (K.unit m) := hsol.map K.unit
  by_cases hall : ∀ w ∈ Λ.targets v t, IsBoundary 𝒞 X' w (a + 1 + 𝒞.depth v - 𝒞.depth w) b
      (Λ.transport K.isTwist v w (K.unit m))
  · choose! f hf hfs hfm using hall
    have hfs' := Λ.isSolution_transportInvSum K.isTwist hfs
    refine Or.inl ⟨a + 1, b - 1, K.ι m - K.j (Λ.transportInvSum K.isTwist v f), by omega,
      ⟨sub_mem (K.ι_mem hm) (K.transportInvSum_mem Λ hf), (hsol.map K.ι).sub (hfs'.map K.j),
        K.negligible_of_parts ?_ ?_⟩, ?_⟩
    · rw [map_sub, map_sub, hrdι, K.d_j, K.r_j,
        Λ.negligible_iff_transport K.isTwist hne (hunit.sub (hfs'.map K.dN))]
      intro w hw
      rw [map_sub, K.transport_dN, Λ.transport_transportInvSum K.isTwist hw]
      exact hfm w hw
    · rw [map_sub, map_sub, K.d_j, K.q_j, K.q_d, K.q_ι, sub_zero]; exact hd.neg
    · rintro ⟨n', hn', hns', hnm'⟩
      refine hnb ⟨-K.q n', ?_, (hns'.map K.q).neg, ?_⟩
      · have := K.q_mem hn'
        rw [show a + 1 - 1 = a by ring, show b - 1 - 1 + 1 = b - 1 by ring] at this
        exact neg_mem this
      · have := hnm'.map K.q
        rwa [map_sub, map_sub, K.q_ι, K.q_j, sub_zero, K.q_d, ← map_neg] at this
  · push Not at hall
    obtain ⟨w, hw, hnbd⟩ := hall
    refine Or.inr ⟨w, hw, ?_⟩
    rw [show l = l - 1 + 1 by ring]
    refine (K.anchor_self (Λ.π_eq hw) (l - 1)).2 ⟨a + 1 + 𝒞.depth v - 𝒞.depth w, b, _,
      by omega, ⟨hrdι ▸ K.transport_mem Λ hw hdι,
        Λ.isSolution_transport' K.isTwist hw hunit, ?_⟩, hnbd⟩
    rw [← K.transport_dN]
    refine (Λ.negligible_iff_transport K.isTwist hne (hunit.map K.dN)).1 ?_ w hw
    rw [K.dN_unit]
    exact hd.map K.unit

end TwistCone

end CellAction
