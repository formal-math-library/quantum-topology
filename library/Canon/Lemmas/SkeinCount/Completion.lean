/-
Lemmas only: the completed skein as a completion.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.SkeinCount.ComponentSkein

/-!
# The completed skein as a completion

Let `F N` be the group of the combinations of monomials `z ^ n L` with `n ≥ N` in the framed skein
`Sk` over the Laurent polynomials in `z` and the framing variables.  The completed skein is the
limit of the quotients `Sk / F N`.

* `SkeinsOnBranes.exists_limit_of_map`: the limit for any group that has the relations of the skein
  and maps to the completed skein.
* `SkeinsOnBranes.exists_limit_componentSkein`: the framed skein with a framing variable for each
  component.
* `SkeinsOnBranes.exists_limit_framedSkein`: the framed skein of a connected manifold.

This file contains lemmas and auxiliary definitions only.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace SeriesSpace

/-- The series with finitely many given coefficients. -/
def ofCoeff : (ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) →+ SeriesSpace IM M where
  toFun p := show seriesSubgroup IM M from ⟨p, by
    obtain ⟨m, hm⟩ := p.support.finite_toSet.bddBelow
    exact ⟨m, fun n hn => Finsupp.notMem_support_iff.1 fun h => absurd (hm h) (not_le.2 hn)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Its coefficients. -/
theorem coeff_ofCoeff (p : ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) (n : ℤ) :
    (ofCoeff p).coeff n = p n :=
  rfl

/-- The part of a series below a degree. -/
def below (N : ℤ) : SeriesSpace IM M →+ ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M where
  toFun f := Finsupp.ofSupportFinite (fun n => if n < N then f.coeff n else 0) (by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ n < m, f.coeff n = 0 := f.2
    refine (Set.finite_Ico m N).subset fun n hn => ?_
    by_cases h : n < N
    · exact ⟨not_lt.1 fun h' => hn (by simp only [if_pos h, hm n h']), h⟩
    · exact absurd (if_neg h) hn)
  map_zero' := by
    ext1 n
    exact ite_self _
  map_add' f g := by
    ext1 n
    change (if n < N then f.coeff n + g.coeff n else 0) =
      (if n < N then f.coeff n else 0) + if n < N then g.coeff n else 0
    split_ifs <;> simp

/-- Its coefficients. -/
theorem below_apply (N n : ℤ) (f : SeriesSpace IM M) :
    below N f n = if n < N then f.coeff n else 0 :=
  rfl

/-- The coefficients of a multiple of a series in one degree. -/
theorem coeff_smul_of_degree_zero (r : LaurentSeries (FramingRing M)) {f : SeriesSpace IM M}
    (hf : ∀ n, n ≠ 0 → f.coeff n = 0) (n : ℤ) : (r • f).coeff n = r.coeff n • f.coeff 0 := by
  refine (HahnModule.coeff_smul r (toHahnModule f) n).trans
    ((Finset.sum_eq_single (n, 0) (fun ij hij hne => ?_) fun hn => ?_).trans rfl)
  · have h1 : ij.1 + ij.2 = n := ((Finset.mem_vaddAntidiagonal _ _).1 hij).2.2
    exact (congrArg _ (hf _ fun h2 => hne (Prod.ext (by omega) h2))).trans (smul_zero _)
  · by_contra h1
    exact hn ((Finset.mem_vaddAntidiagonal _ _).2 ⟨fun h2 => h1 (by rw [h2, zero_smul]),
      fun h2 => h1 ((congrArg _ h2).trans (smul_zero _)), add_zero n⟩)

/-- The coefficients of a multiple of a series in two degrees. -/
theorem coeff_smul_of_two_degrees (r : LaurentSeries (FramingRing M)) {f : SeriesSpace IM M}
    (hf : ∀ n, n ≠ 0 → n ≠ 1 → f.coeff n = 0) (n : ℤ) :
    (r • f).coeff n = r.coeff n • f.coeff 0 + r.coeff (n - 1) • f.coeff 1 := by
  let g : SeriesSpace IM M := ofCoeff (Finsupp.single 0 (f.coeff 0))
  let g' : SeriesSpace IM M := ofCoeff (Finsupp.single 0 (f.coeff 1))
  have hg : ∀ n, n ≠ 0 → g.coeff n = 0 := fun n hn => Finsupp.single_eq_of_ne hn
  have hg' : ∀ n, n ≠ 0 → g'.coeff n = 0 := fun n hn => Finsupp.single_eq_of_ne hn
  have h0 : g.coeff 0 = f.coeff 0 := Finsupp.single_eq_same
  have h0' : g'.coeff 0 = f.coeff 1 := Finsupp.single_eq_same
  have e : f = g + (HahnSeries.single 1 1 : LaurentSeries (FramingRing M)) • g' := ext fun n => by
    refine Eq.trans ?_ (congrArg (g.coeff n + ·) (coeff_single_smul 1 n 1 g').symm)
    rw [one_smul]
    by_cases h : n = 0
    · rw [h, h0, hg' _ (by norm_num), add_zero]
    · rw [hg _ h, zero_add]
      by_cases h' : n = 1
      · rw [h', sub_self, h0']
      · rw [hg' _ (by omega), hf n h h']
  have h1 : r • f = r • g + (HahnSeries.single 1 1 : LaurentSeries (FramingRing M)) • r • g' := by
    conv_lhs => rw [e]
    rw [smul_add, smul_smul, smul_smul, mul_comm r]
  rw [h1]
  refine (congrArg ((r • g).coeff n + ·) (coeff_single_smul 1 n 1 (r • g'))).trans ?_
  rw [one_smul, coeff_smul_of_degree_zero r hg, coeff_smul_of_degree_zero r hg', h0, h0']

end SeriesSpace

variable [IsManifold IM ∞ M]

/-- The relations have the degrees `0` and `1`. -/
theorem coeff_eq_zero_of_mem_relators {o : Manifold.Orientation IM M} {x : SeriesSpace IM M}
    (hx : x ∈ relators o) {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : x.coeff n = 0 := by
  have hl : ∀ c : OrientedLinkClass IM M, (SeriesSpace.link c).coeff n = 0 := fun c => by
    rw [SeriesSpace.coeff_link, if_neg h0]
  have hz : ∀ c : OrientedLinkClass IM M, ((HahnSeries.single 1 1 :
      LaurentSeries (FramingRing M)) • SeriesSpace.link c).coeff n = 0 := fun c => by
    rw [SeriesSpace.coeff_single_smul_link, if_neg h1]
  have ha : ∀ (m : M) (k : ℤ) (c : OrientedLinkClass IM M),
      (framingPower m k • SeriesSpace.link c).coeff n = 0 := fun m k c => by
    rw [framingPower, SeriesSpace.coeff_single_smul_link, if_neg h0]
  rcases hx with (⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, _, rfl⟩
  · rw [SeriesSpace.coeff_sub, SeriesSpace.coeff_sub, hl, hl, hz, sub_zero, sub_zero]
  · rw [SeriesSpace.coeff_sub, hl, ha, sub_zero]
  · rw [SeriesSpace.coeff_sub, hz, sub_smul, SeriesSpace.coeff_sub, ha, ha, sub_zero, sub_zero]

/-- The finite series that start in degree `N`. -/
def startAt (IM : ModelWithCorners ℝ F HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
    (N : ℤ) : AddSubgroup (ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) where
  carrier := {p | ∀ n < N, p n = 0}
  zero_mem' _ _ := rfl
  add_mem' hp hq n hn := by rw [Finsupp.add_apply, hp n hn, hq n hn, add_zero]
  neg_mem' hp n hn := by rw [Finsupp.neg_apply, hp n hn, neg_zero]

section Limit

variable {S : Type*} [AddCommGroup S] {o : Manifold.Orientation IM M}
  {ψ : (ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) →+ S}

/-- If the relations hold in `S`, then the part below `N` of a consequence of the relations is a
combination of monomials of degree at least `N`. -/
theorem map_below_mem (hrel : ∀ x ∈ relators o, ∀ (m : ℤ) (a : FramingRing M),
      ψ (Finsupp.single m (a • x.coeff 0) + Finsupp.single (m + 1) (a • x.coeff 1)) = 0)
    {f : SeriesSpace IM M} (hf : f ∈ relationClosure o) (N : ℤ) :
    ψ (SeriesSpace.below N f) ∈ (startAt IM M N).map ψ := by
  obtain ⟨x, hx, hxf⟩ := hf N
  have e : SeriesSpace.below N f = SeriesSpace.below N x := by
    ext1 n
    rw [SeriesSpace.below_apply, SeriesSpace.below_apply]
    split_ifs with h
    · exact (hxf n h).symm
    · rfl
  rw [e]
  clear e hxf hf
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | smul_mem r x hx =>
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ n < m, r.coeff n = 0 :=
      ⟨r.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩
    have e : SeriesSpace.below N (r • x) =
        (∑ n ∈ Finset.Ico m N, (Finsupp.single n (r.coeff n • x.coeff 0) +
          Finsupp.single (n + 1) (r.coeff n • x.coeff 1))) -
            Finsupp.single N (r.coeff (N - 1) • x.coeff 1) := by
      ext1 n
      rw [SeriesSpace.below_apply, SeriesSpace.coeff_smul_of_two_degrees r fun n h0 h1 =>
        coeff_eq_zero_of_mem_relators hx h0 h1, Finsupp.sub_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
        ← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_Ico]
      have h0 : ∀ n < m, r.coeff n • x.coeff 0 = 0 := fun n hn => by rw [hm n hn, zero_smul]
      have h1 : ∀ n < m, r.coeff n • x.coeff 1 = 0 := fun n hn => by rw [hm n hn, zero_smul]
      rcases lt_trichotomy n N with h | rfl | h
      · rw [if_pos h, if_neg h.ne', sub_zero]
        congr 1
        · split_ifs with h'
          · rfl
          · exact h0 n (by omega)
        · split_ifs with h'
          · rfl
          · exact h1 _ (by omega)
      · rw [if_neg (lt_irrefl _), if_neg (by omega), if_pos rfl, zero_add, eq_comm, sub_eq_zero]
        split_ifs with h'
        · rfl
        · exact (h1 _ (by omega)).symm
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero,
          sub_zero]
    have h : ψ (∑ n ∈ Finset.Ico m N, (Finsupp.single n (r.coeff n • x.coeff 0) +
          Finsupp.single (n + 1) (r.coeff n • x.coeff 1))) = 0 :=
      (map_sum ψ _ _).trans (Finset.sum_eq_zero fun n _ => hrel x hx n _)
    rw [e]
    refine (congrArg (· ∈ _) ((map_sub ψ _ _).trans (congrArg (· - _) h))).mpr ?_
    rw [zero_sub]
    exact neg_mem ⟨_, fun n hn => Finsupp.single_eq_of_ne hn.ne, rfl⟩

omit [IsManifold IM ∞ M] in
/-- The groups of combinations of monomials of degree at least `N` decrease. -/
theorem map_startAt_antitone : Antitone fun N => (startAt IM M N).map ψ := fun _ _ h =>
  AddSubgroup.map_mono fun _ hp n hn => hp n (hn.trans_le h)

/-- **The completed skein as a limit.**  Let the monomials `ψ (single n x)`, with `x` a combination
of links, generate `S`, let the relations of the framed skein hold in `S` and let `S` map to the
completed skein, monomials to monomials.  Then the completed skein is the limit of the quotients of
`S` by the combinations of monomials of degree at least `N`. -/
theorem exists_limit_of_map (hψ : Function.Surjective ψ)
    (hrel : ∀ x ∈ relators o, ∀ (m : ℤ) (a : FramingRing M),
      ψ (Finsupp.single m (a • x.coeff 0) + Finsupp.single (m + 1) (a • x.coeff 1)) = 0)
    {Φ : S →+ CompletedSkein o} (hΦ : ∀ p, Φ (ψ p) = CompletedSkein.mk o (.ofCoeff p)) :
    ∃ e : CompletedSkein o →+ ∀ N : ℤ, S ⧸ (startAt IM M N).map ψ,
      Function.Injective e ∧ Set.range e = {s | ∀ N N', ∃ x : S, ↑x = s N ∧ ↑x = s N'} ∧
        ∀ x N, e (Φ x) N = x := by
  have hs : Function.Surjective (CompletedSkein.mk o) := Submodule.mkQ_surjective _
  let E : SeriesSpace IM M →+ ∀ N : ℤ, S ⧸ (startAt IM M N).map ψ :=
    AddMonoidHom.pi fun N => (QuotientAddGroup.mk' _).comp (ψ.comp (SeriesSpace.below N))
  have hE : (CompletedSkein.mk o).ker ≤ E.ker := fun f hf => funext fun N =>
    (QuotientAddGroup.eq_zero_iff _).2 (map_below_mem hrel
      ((Submodule.Quotient.mk_eq_zero _).1 hf) N)
  let e := (CompletedSkein.mk o).liftOfSurjective hs ⟨E, hE⟩
  have he : ∀ f N, e (CompletedSkein.mk o f) N = ψ (SeriesSpace.below N f) := fun f N =>
    congrFun ((CompletedSkein.mk o).liftOfRightInverse_comp_apply _ _ ⟨E, hE⟩ f) N
  have hp : ∀ (p : ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) (f : SeriesSpace IM M) (N : ℤ),
      (∀ n < N, f.coeff n = p n) →
        (ψ (SeriesSpace.below N f) : S ⧸ (startAt IM M N).map ψ) = ψ p := fun p f N h =>
    QuotientAddGroup.eq.2 ⟨-SeriesSpace.below N f + p, fun n hn => by
      rw [Finsupp.add_apply, Finsupp.neg_apply, SeriesSpace.below_apply, if_pos hn, h n hn,
        neg_add_cancel], (map_add ψ _ _).trans (congrArg (· + _) (map_neg ψ _))⟩
  have hc : ∀ f N N', ∃ x : S, ↑x = e (CompletedSkein.mk o f) N ∧
      ↑x = e (CompletedSkein.mk o f) N' := fun f N N' => by
    refine ⟨ψ (SeriesSpace.below (max N N') f), ?_, ?_⟩
    all_goals
      rw [he]
      refine (hp _ f _ fun n hn => ?_).symm
      rw [SeriesSpace.below_apply, if_pos (by omega)]
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun y hy => ?_, Set.ext fun s => ⟨?_, fun h => ?_⟩,
    fun x N => ?_⟩
  · obtain ⟨f, rfl⟩ := hs y
    refine (Submodule.Quotient.mk_eq_zero _).2 fun N => ?_
    obtain ⟨p, hpN, hpf⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((he f N).symm.trans
      (congrFun hy N))
    have h := (hΦ p).symm.trans ((congrArg Φ hpf).trans (hΦ _))
    obtain ⟨q, hq, hqN⟩ := (Submodule.Quotient.eq _).1 h.symm N
    refine ⟨q, hq, fun n hn => (hqN n hn).trans ?_⟩
    rw [SeriesSpace.coeff_sub, SeriesSpace.coeff_ofCoeff, SeriesSpace.coeff_ofCoeff, hpN n hn,
      sub_zero, SeriesSpace.below_apply, if_pos hn]
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := hs y
    exact hc f
  · choose x hx using fun N => QuotientAddGroup.mk_surjective (s N)
    have hd : ∀ i : ℕ, ∃ p ∈ startAt IM M i, ψ p = x (i + 1) - x i := fun i => by
      obtain ⟨y, hy, hy'⟩ := h i (i + 1)
      have h1 := QuotientAddGroup.eq.1 ((hx i).trans hy.symm)
      have h2 := map_startAt_antitone (by omega : (i : ℤ) ≤ i + 1)
        (QuotientAddGroup.eq.1 (hy'.trans (hx (i + 1)).symm))
      have h3 := add_mem h1 h2
      rw [← add_assoc, add_neg_cancel_right, neg_add_eq_sub] at h3
      exact h3
    choose p hpi hpx using hd
    obtain ⟨p₀, hp₀⟩ := hψ (x 0)
    obtain ⟨m, hm⟩ := p₀.support.finite_toSet.bddBelow
    let f : SeriesSpace IM M := show seriesSubgroup IM M from
      ⟨fun n => p₀ n + ∑ i ∈ Finset.range (n.toNat + 1), p i n, min m 0, fun n hn => by
        change p₀ n + _ = 0
        rw [Finset.sum_eq_zero fun i _ => hpi i n (by omega), add_zero]
        exact Finsupp.notMem_support_iff.1 fun h => absurd (hm h) (by omega)⟩
    have hf : ∀ K : ℕ, e (CompletedSkein.mk o f) K = s K := fun K => by
      rw [he, hp (p₀ + ∑ i ∈ Finset.range K, p i) f K fun n hn => ?_, ← hx K]
      · refine congrArg _ ((map_add ψ _ _).trans ?_)
        rw [hp₀]
        refine (congrArg (x 0 + ·) (map_sum ψ _ _)).trans ?_
        rw [Finset.sum_congr rfl fun i _ => hpx i]
        have := Finset.sum_range_sub (fun i : ℕ => x i) K
        push_cast at this
        rw [this, add_sub_cancel]
      · rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
        refine congrArg (p₀ n + ·) (Finset.sum_congr_of_eq_on_inter (fun i hi hi' => hpi i n ?_)
          (fun i hi hi' => hpi i n ?_) fun _ _ _ => rfl)
        all_goals
          rw [Finset.mem_range] at hi hi'
          omega
    refine ⟨CompletedSkein.mk o f, funext fun N => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hc f N N.toNat
    obtain ⟨z, hz, hz'⟩ := h N N.toNat
    rw [← hy, ← hz]
    exact QuotientAddGroup.eq.2 (map_startAt_antitone (Int.self_le_toNat N)
      (QuotientAddGroup.eq.1 (hy'.trans ((hf _).trans hz'.symm))))
  · obtain ⟨p, rfl⟩ := hψ x
    rw [hΦ, he]
    exact hp p _ N fun n _ => rfl

end Limit

section Ring

variable {R : Type*} [CommRing R] (ρ : R →+* LaurentSeries (FramingRing M))
  (μ : ℤ → FramingRing M →+ R)

omit [IsManifold IM ∞ M]

/-- Combinations of links over a ring of series as series. -/
def toSeries : (OrientedLinkClass IM M →₀ R) →+ SeriesSpace IM M :=
  Finsupp.liftAddHom fun c => ((LinearMap.toSpanSingleton (LaurentSeries (FramingRing M)) _
    (SeriesSpace.link c)).toAddMonoidHom).comp ρ.toAddMonoidHom

/-- The series of a multiple of a link. -/
theorem toSeries_single (c : OrientedLinkClass IM M) (r : R) :
    toSeries ρ (Finsupp.single c r) = ρ r • SeriesSpace.link c :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The series of a multiple of a combination of links. -/
theorem toSeries_smul (r : R) (f : OrientedLinkClass IM M →₀ R) :
    toSeries ρ (r • f) = ρ r • toSeries ρ f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, smul_add]
  | single c s =>
    rw [Finsupp.smul_single, toSeries_single, toSeries_single, smul_eq_mul, map_mul, mul_smul]

/-- A combination of monomials `z ^ n r L` as a combination of links. -/
def ofMonomials :
    (ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) →+ OrientedLinkClass IM M →₀ R :=
  Finsupp.liftAddHom fun n => Finsupp.mapRange.addMonoidHom (μ n)

/-- The value at a monomial. -/
theorem ofMonomials_single (n : ℤ) (c : OrientedLinkClass IM M) (r : FramingRing M) :
    ofMonomials μ (Finsupp.single n (Finsupp.single c r)) = Finsupp.single c (μ n r) :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (Finsupp.mapRange_single (hf := map_zero _))

variable {ρ μ}

/-- If the monomials generate the ring, then they generate the combinations of links. -/
theorem ofMonomials_surjective (hμ : AddSubmonoid.closure {x | ∃ n r, x = μ n r} = ⊤) :
    Function.Surjective (ofMonomials μ : _ → OrientedLinkClass IM M →₀ R) := fun f => by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨p, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := hg
    exact ⟨p + q, map_add _ _ _⟩
  | single c r =>
    have hr : r ∈ AddSubmonoid.closure {x | ∃ n r, x = μ n r} := hμ ▸ AddSubmonoid.mem_top r
    induction hr using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, (map_zero _).trans (Finsupp.single_zero _).symm⟩
    | add r r' _ _ h h' =>
      obtain ⟨p, hp⟩ := h
      obtain ⟨q, hq⟩ := h'
      exact ⟨p + q, (map_add _ _ _).trans (by rw [hp, hq, Finsupp.single_add])⟩
    | mem r h =>
      obtain ⟨n, r, rfl⟩ := h
      exact ⟨_, ofMonomials_single μ n c r⟩

/-- Combinations of monomials are the series with these coefficients. -/
theorem toSeries_ofMonomials (hρ : ∀ n r, ρ (μ n r) = HahnSeries.single n r)
    (p : ℤ →₀ OrientedLinkClass IM M →₀ FramingRing M) :
    toSeries ρ (ofMonomials μ p) = SeriesSpace.ofCoeff p := by
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | single n x =>
    induction x using Finsupp.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, map_add, hx, hy]
    | single c r =>
      rw [ofMonomials_single, toSeries_single, hρ]
      refine SeriesSpace.ext fun m => ?_
      rw [SeriesSpace.coeff_single_smul_link, SeriesSpace.coeff_ofCoeff, Finsupp.single_apply]
      simp only [eq_comm]

/-- Combinations of links with the same series are equal. -/
theorem toSeries_injective (hμ : AddSubmonoid.closure {x | ∃ n r, x = μ n r} = ⊤)
    (hρ : ∀ n r, ρ (μ n r) = HahnSeries.single n r) :
    Function.Injective (toSeries ρ : (OrientedLinkClass IM M →₀ R) → SeriesSpace IM M) :=
  (injective_iff_map_eq_zero _).2 fun f hf => by
    obtain ⟨p, rfl⟩ := ofMonomials_surjective hμ f
    rw [toSeries_ofMonomials hρ] at hf
    have : p = 0 := Finsupp.ext fun n => congrArg (fun f => SeriesSpace.coeff f n) hf
    rw [this, map_zero]

end Ring

section Relations

variable {R : Type*} [CommRing R] {ρ : R →+* LaurentSeries (FramingRing M)}
  {a : ConnectedComponents M → R} {z : R} {δ : ConnectedComponents M → R}
  {o : Manifold.Orientation IM M}

/-- Each relation between series is a consequence of the relations over the smaller ring. -/
theorem exists_toSeries_eq_of_mem_relators (ha : ∀ m : M, ρ (a m) = framingPower m 1)
    (hz : ρ z = HahnSeries.single 1 1)
    (hδ : ∀ m : M, ρ (z * δ m) = framingPower m 1 - framingPower m (-1))
    {x : SeriesSpace IM M} (hx : x ∈ relators o) :
    ∃ y, ComponentSkein.proj o a z δ y = 0 ∧ toSeries ρ y = x := by
  rcases hx with (h | h) | h
  · obtain ⟨n, m, bp, bm, bz, hp, hm, hbz, h, rfl⟩ := h
    refine ⟨_, ComponentSkein.proj_eq_zero_iff.2 (Submodule.subset_span
      (Or.inl (Or.inl ⟨n, m, bp, bm, bz, hp, hm, hbz, h, rfl⟩))), ?_⟩
    rw [map_sub, map_sub, toSeries_smul, toSeries_single, toSeries_single, toSeries_single, map_one,
      one_smul, one_smul, one_smul, hz]
  · obtain ⟨n, b, k, c, hb, hc, h, rfl⟩ := h
    refine ⟨_, ComponentSkein.proj_eq_zero_iff.2 (Submodule.subset_span
      (Or.inl (Or.inr ⟨n, b, k, c, hb, hc, h, rfl⟩))), ?_⟩
    rw [map_sub, toSeries_smul, toSeries_single, toSeries_single, map_one, one_smul, one_smul, ha]
  · obtain ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩ := h
    refine ⟨z • _, ComponentSkein.proj_eq_zero_iff.2 (Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩))), ?_⟩
    rw [toSeries_smul, map_sub, toSeries_smul, toSeries_single, toSeries_single, map_one, one_smul,
      one_smul, smul_sub, smul_smul, ← map_mul, hδ, hz]

/-- The consequences of the relations over the smaller ring are zero in the completed skein. -/
theorem mk_toSeries_eq_zero (ha : ∀ m : M, ρ (a m) = framingPower m 1)
    (hz : ρ z = HahnSeries.single 1 1)
    (hδ : ∀ m : M, ρ (z * δ m) = framingPower m 1 - framingPower m (-1))
    {y : OrientedLinkClass IM M →₀ R} (hy : ComponentSkein.proj o a z δ y = 0) :
    CompletedSkein.mk o (toSeries ρ y) = 0 := by
  have hy' := ComponentSkein.proj_eq_zero_iff.1 hy
  clear hy
  induction hy' using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add f g _ _ hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | smul r f _ hf => rw [toSeries_smul, CompletedSkein.mk_smul, hf, smul_zero]
  | mem f hf =>
    rcases hf with (h | h) | h
    · obtain ⟨n, m, bp, bm, bz, hp, hm, hbz, h, rfl⟩ := h
      rw [map_sub (toSeries ρ), map_sub (toSeries ρ), toSeries_smul, toSeries_single,
        toSeries_single, toSeries_single, map_one, one_smul, one_smul, one_smul, hz]
      exact mk_eq_zero_of_mem_relators (Or.inl (Or.inl ⟨n, m, bp, bm, bz, hp, hm, hbz, h, rfl⟩))
    · obtain ⟨n, b, k, c, hb, hc, h, rfl⟩ := h
      rw [map_sub (toSeries ρ), toSeries_smul, toSeries_single, toSeries_single, map_one, one_smul,
        one_smul, ha]
      exact mk_eq_zero_of_mem_relators (Or.inl (Or.inr ⟨n, b, k, c, hb, hc, h, rfl⟩))
    · obtain ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩ := h
      have h1 := congrArg ((HahnSeries.single (-1) 1 : LaurentSeries (FramingRing M)) • ·)
        (mk_eq_zero_of_mem_relators (Or.inr ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩))
      have h2 : (HahnSeries.single (-1) 1 : LaurentSeries (FramingRing M)) * HahnSeries.single 1 1 =
          1 := by
        rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
        rfl
      simp only [smul_zero, ← CompletedSkein.mk_smul, smul_sub, smul_smul, h2, one_smul, ← hδ,
        map_mul, hz, ← mul_assoc, one_mul] at h1
      rw [map_sub (toSeries ρ), toSeries_smul, toSeries_single, toSeries_single, map_one, one_smul,
        one_smul]
      exact h1

/-- **The completed skein is the completion of the skein.**  Let the monomials `μ n r = z ^ n r`
generate a ring `R` of series, for instance the Laurent polynomials in `z` and the framing
variables.  Let `F N` be the group of the combinations of the `z ^ n r L` with `n ≥ N` in the framed
skein over `R`.  This skein maps to the completed skein, links to links, and the completed skein is
the limit of the quotients by the `F N`: its elements are the compatible families of classes. -/
theorem exists_limit_componentSkein (ha : ∀ m : M, ρ (a m) = framingPower m 1)
    (hz : ρ z = HahnSeries.single 1 1)
    (hδ : ∀ m : M, ρ (z * δ m) = framingPower m 1 - framingPower m (-1))
    {μ : ℤ → FramingRing M →+ R} (hμ : AddSubmonoid.closure {x | ∃ n r, x = μ n r} = ⊤)
    (hρ : ∀ n r, ρ (μ n r) = HahnSeries.single n r) :
    ∃ (Φ : ComponentSkein o a z δ →+ CompletedSkein o)
      (F : ℤ → AddSubgroup (ComponentSkein o a z δ))
      (e : CompletedSkein o →+ ∀ N : ℤ, ComponentSkein o a z δ ⧸ F N),
      (∀ r c, Φ (r • .mk o a z δ c) = .mk o (ρ r • .link c)) ∧
      (∀ N, F N = AddSubgroup.closure {x | ∃ n ≥ N, ∃ r c, x = μ n r • .mk o a z δ c}) ∧
      (∀ x N, e (Φ x) N = x) ∧ Function.Injective e ∧
        Set.range e = {s | ∀ N N', ∃ x : ComponentSkein o a z δ, ↑x = s N ∧ ↑x = s N'} := by
  let P := (ComponentSkein.proj o a z δ).toAddMonoidHom
  have hP : Function.Surjective P := ComponentSkein.proj_surjective _ _ _ _
  have hk : P.ker ≤ ((CompletedSkein.mk o).comp (toSeries ρ)).ker := fun y hy =>
    mk_toSeries_eq_zero ha hz hδ hy
  let Φ := P.liftOfSurjective hP ⟨(CompletedSkein.mk o).comp (toSeries ρ), hk⟩
  have hΦ : ∀ y, Φ (P y) = CompletedSkein.mk o (toSeries ρ y) := fun y =>
    P.liftOfRightInverse_comp_apply _ _ ⟨(CompletedSkein.mk o).comp (toSeries ρ), hk⟩ y
  have hs : ∀ (r : R) c, r • ComponentSkein.mk o a z δ c = P (Finsupp.single c r) := fun r c =>
    (map_smul (ComponentSkein.proj o a z δ) r _).symm.trans
      (congrArg P (Finsupp.smul_single_one c r))
  have hrel : ∀ x ∈ relators o, ∀ (m : ℤ) (b : FramingRing M), P.comp (ofMonomials μ)
      (Finsupp.single m (b • x.coeff 0) + Finsupp.single (m + 1) (b • x.coeff 1)) = 0 := by
    intro x hx m b
    obtain ⟨y, hy, hyx⟩ := exists_toSeries_eq_of_mem_relators ha hz hδ hx
    have h : ofMonomials μ (Finsupp.single m (b • x.coeff 0) +
        Finsupp.single (m + 1) (b • x.coeff 1)) = μ m b • y := by
      refine toSeries_injective hμ hρ ?_
      rw [toSeries_ofMonomials hρ, toSeries_smul, hyx, hρ]
      refine SeriesSpace.ext fun n => ?_
      rw [SeriesSpace.coeff_single_smul, SeriesSpace.coeff_ofCoeff, Finsupp.add_apply]
      by_cases h0 : n = m
      · rw [h0, sub_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega), add_zero]
      · rw [Finsupp.single_eq_of_ne h0, zero_add]
        by_cases h1 : n = m + 1
        · rw [h1, add_sub_cancel_left, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne h1,
            coeff_eq_zero_of_mem_relators hx (by omega) (by omega), smul_zero]
    exact (congrArg P h).trans ((map_smul (ComponentSkein.proj o a z δ) _ y).trans
      ((congrArg _ hy).trans (smul_zero _)))
  obtain ⟨e, he, he', he''⟩ := exists_limit_of_map (o := o) (ψ := P.comp (ofMonomials μ))
    (hP.comp (ofMonomials_surjective hμ)) hrel (Φ := Φ)
    (fun p => (hΦ _).trans (congrArg _ (toSeries_ofMonomials hρ p)))
  refine ⟨Φ, _, e, fun r c => ?_, fun N => le_antisymm ?_ ?_, he'', he, he'⟩
  · rw [hs, hΦ, toSeries_single]
  · rintro _ ⟨p, hp, rfl⟩
    have h : ∀ n ≥ N, ∀ x, P (ofMonomials μ (Finsupp.single n x)) ∈ AddSubgroup.closure
        {x | ∃ n ≥ N, ∃ r c, x = μ n r • ComponentSkein.mk o a z δ c} := fun n hn x => by
      induction x using Finsupp.induction_linear with
      | zero => rw [Finsupp.single_zero, map_zero, map_zero]; exact zero_mem _
      | add x y hx hy => rw [Finsupp.single_add, map_add, map_add]; exact add_mem hx hy
      | single c r =>
        rw [ofMonomials_single, ← hs]
        exact AddSubgroup.subset_closure ⟨n, hn, r, c, rfl⟩
    rw [← p.sum_single, Finsupp.sum, map_sum]
    exact sum_mem fun n hn => h n (not_lt.1 fun h' => Finsupp.mem_support_iff.1 hn (hp n h')) _
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨n, hn, r, c, rfl⟩
    exact ⟨Finsupp.single n (Finsupp.single c r), fun m hm => Finsupp.single_eq_of_ne (by omega),
      (congrArg P (ofMonomials_single μ n c r)).trans (hs _ c).symm⟩

end Relations

omit [ChartedSpace HM M] [IsManifold IM ∞ M]

variable (M) in
/-- Laurent polynomials in `z` as Laurent series. -/
def toLaurentSeries : LaurentPolynomial (FramingRing M) →+* LaurentSeries (FramingRing M) :=
  LaurentPolynomial.eval₂ HahnSeries.C (Units.mk (HahnSeries.single 1 1) (HahnSeries.single (-1) 1)
    (by rw [HahnSeries.single_mul_single]; simp) (by rw [HahnSeries.single_mul_single]; simp))

/-- A monomial as a Laurent series. -/
theorem toLaurentSeries_single (n : ℤ) (r : FramingRing M) :
    toLaurentSeries M (.single n r) = HahnSeries.single n r := by
  have h : ∀ n : ℤ, (((Units.mk (HahnSeries.single 1 1) (HahnSeries.single (-1) 1)
      (by rw [HahnSeries.single_mul_single]; simp) (by rw [HahnSeries.single_mul_single]; simp) :
        (LaurentSeries (FramingRing M))ˣ) ^ n).val) = HahnSeries.single n 1 := fun n => by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n h => rw [zpow_add_one, Units.val_mul, h, HahnSeries.single_mul_single, one_mul]
    | pred n h =>
      rw [zpow_sub_one, Units.val_mul, h]
      exact HahnSeries.single_mul_single.trans (by rw [one_mul]; rfl)
  rw [LaurentPolynomial.single_eq_C_mul_T, toLaurentSeries, LaurentPolynomial.eval₂_C_mul_T, h]
  simp [HahnSeries.C_apply, HahnSeries.single_mul_single]

/-- The monomials generate the Laurent polynomials. -/
theorem closure_single : AddSubmonoid.closure {x : LaurentPolynomial (FramingRing M) |
    ∃ n r, x = AddMonoidAlgebra.singleAddHom n r} = ⊤ :=
  eq_top_iff.2 fun r _ => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add r r' h h' => exact add_mem (h trivial) (h' trivial)
    | single n r => exact AddSubmonoid.subset_closure ⟨n, r, rfl⟩

variable [ChartedSpace HM M] [IsManifold IM ∞ M]

open LaurentPolynomial (T) in
/-- **The completed skein is the completion of the skein.**  Let `Sk` be the framed skein of a
connected manifold `M` over `ℤ[a^±, z^±]`, with `δ = (a - a⁻¹) / z`, and let `F N` be the group of
the combinations of the `z ^ n L` with `n ≥ N` over `ℤ[a^±]`.  The skein `Sk` maps to the completed
skein, links to links, and the completed skein is the limit of the quotients `Sk / F N`: its
elements are the compatible families of classes.  So an element of `Sk` is zero in the completed
skein exactly if it lies in every `F N`. -/
theorem exists_limit_framedSkein [ConnectedSpace M] (o : Manifold.Orientation IM M) (p : M)
    {a δ : LaurentPolynomial (FramingRing M)} (ha : a = framingVariable ↑p 1)
    (hδ : T 1 * δ = a - framingVariable ↑p (-1)) :
    ∃ (Φ : Homfly.FramedSkein o a (T 1) δ →+ CompletedSkein o)
      (F : ℤ → AddSubgroup (Homfly.FramedSkein o a (T 1) δ))
      (e : CompletedSkein o →+ ∀ N, Homfly.FramedSkein o a (T 1) δ ⧸ F N),
      (∀ r m (b : Fin m → ℝ × ℝ → M) hb, Φ (r • .mk o a _ δ b hb) =
        .mk o (toLaurentSeries M r • .link (.mk b hb))) ∧
      (∀ N, F N = AddSubgroup.closure {x | ∃ n ≥ N, ∃ r m, ∃ (b : Fin m → ℝ × ℝ → M) (hb : _),
        x = (.single n r : LaurentPolynomial (FramingRing M)) • .mk o a _ δ b hb}) ∧
      (∀ x N, e (Φ x) N = x) ∧ Function.Injective e ∧ Set.range e =
        {s | ∀ N N', ∃ x : Homfly.FramedSkein o a (T 1) δ, ↑x = s N ∧ ↑x = s N'} := by
  have h1 : ∀ (q : M) (k : ℤ), framingPower q k = framingPower p k := fun q k =>
    congrArg (fun i => HahnSeries.single 0 (.single (.single i k) 1 : FramingRing M))
      (Subsingleton.elim _ _)
  have h2 : ∀ k, toLaurentSeries M (framingVariable (p : ConnectedComponents M) k) =
      framingPower p k := fun k => toLaurentSeries_single 0 _
  obtain ⟨Φ, F, e, hΦ, hF, he⟩ := exists_limit_componentSkein (o := o) (a := fun _ => a) (z := T 1)
    (δ := fun _ => δ) (ρ := toLaurentSeries M) (μ := AddMonoidAlgebra.singleAddHom)
    (fun m => by rw [ha, h2, h1 m]) (toLaurentSeries_single 1 1)
    (fun m => by rw [hδ, map_sub, ha, h2, h2, h1 m, h1 m]) closure_single toLaurentSeries_single
  refine ⟨Φ, F, e, fun r m b hb => hΦ r _, fun N => (hF N).trans ?_, he⟩
  congr 1
  ext x
  constructor
  · rintro ⟨n, hn, r, ⟨m, b, hb⟩, rfl⟩
    exact ⟨n, hn, r, m, b, hb, rfl⟩
  · rintro ⟨n, hn, r, m, b, hb, rfl⟩
    exact ⟨n, hn, r, .mk b hb, rfl⟩

end SkeinsOnBranes

end
