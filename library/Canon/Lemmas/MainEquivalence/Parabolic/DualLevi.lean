/-
Levi subgroups of dual groups.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Levi subgroups of dual groups

Let two pinned groups be dual to each other. A dominant one-parameter group `l` of the one and a
dominant one-parameter group `m` of the other that vanish on the same simple roots have dual
centralisers, with the inherited pinnings. Every `l` has such an `m`: the sum of the roots `α`
with the multiplicities `l α`.

## Main results

* `MainEquivalence.hasBasedRootDatum_leviPinning`: the based root datum of a Levi subgroup.
* `MainEquivalence.isDual_leviPinning`: the Levi subgroups are dual.
* `MainEquivalence.exists_isDominant_dual`: every Levi subgroup has a dual one.
-/

noncomputable section

universe u

open HopfAlgebra RootPairing SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

section Datum

variable {ι Y : Type u} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

/-- The based root datum of a Levi subgroup: the roots on which the one-parameter group vanishes,
with the simple roots among them. -/
theorem hasBasedRootDatum_leviPinning (hH : IsReductive k H) {P : Pinning k H X}
    (hR : P.HasBasedRootDatum R b) {l : X →+ ℤ} (hl : P.IsDominant l) :
    ∃ c : (leviDatum R l).Base, (leviPinning hH P hl).HasBasedRootDatum (leviDatum R l) c ∧
      ∀ i, i ∈ c.support ↔ i.1 ∈ b.support := by
  obtain ⟨ι₀, _, R₀, -, hred, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨F⟩ := F₀.exists_ofHasBasedRootDatum hR
  obtain ⟨b₀, -, hb₀⟩ := F₀.exists_hasBasedRootDatum
  have : R.IsReduced := hb₀.isReduced hR hred
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨c, -, hc⟩ := RootDecomposition.exists_hasBasedRootDatum
    (P := leviBorelTorus hH P.toBorelTorus l) (leviDecomposition F l)
  refine ⟨c, hc, fun i => ?_⟩
  have h1 := Set.ext_iff.1 hc.image_support ((leviDatum R l).root i)
  rw [(leviDatum R l).root.injective.mem_set_image, simpleRoots_leviBorelTorus hH _ hl] at h1
  have h2 := Set.ext_iff.1 hR.image_support (R.root i.1)
  rw [R.root.injective.mem_set_image] at h2
  exact h1.trans ((and_iff_left i.2).trans h2.symm)

end Datum

section Sum

variable {ι : Type u} [Fintype ι] {R : RootDatum ι X (Module.Dual ℤ X)}
  (hev : ∀ x c, R.toLinearMap x c = c x) (l : X →+ ℤ)

include hev in
omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The sum of the roots `α` with the multiplicities `l α` has the sign of `l β` on the coroot of
`β`. -/
theorem two_mul_sum_apply_coroot (j : ι) :
    2 * ∑ i, l (R.root i) * R.coroot j (R.root i) =
      l (R.root j) * ∑ i, R.coroot j (R.root i) ^ 2 := by
  have h2 : R.coroot j (R.root j) = 2 := (hev _ _).symm.trans (R.root_coroot_two j)
  have hr : ∀ i, R.root (R.reflectionPerm j i) = R.root i - R.coroot j (R.root i) • R.root j :=
    fun i => by rw [← R.reflectionPerm_root, hev]
  have h := Equiv.sum_comp (R.reflectionPerm j) fun i => l (R.root i) * R.coroot j (R.root i)
  simp only [hr, map_sub, map_zsmul, smul_eq_mul, h2] at h
  rw [two_mul]
  nth_rewrite 1 [← h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Sum

section Dual

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  {l : X →+ ℤ} {m : Module.Dual ℤ X →+ ℤ}

/-- **Levi subgroups of dual groups are dual**, if their one-parameter groups vanish on the same
simple roots. -/
theorem isDual_leviPinning (hH : IsReductive k H) (hHd : IsReductive k Hd) (h : P.IsDual Pd)
    (hl : P.IsDominant l) (hm : Pd.IsDominant m)
    (hlm : ∀ α ∈ P.simpleRoots, ∀ c : Module.Dual ℤ X, P.IsCoroot α c.toAddMonoidHom →
      (l α = 0 ↔ m c = 0)) :
    (leviPinning hH P hl).IsDual (leviPinning hHd Pd hm) := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := h
  obtain ⟨c, hc, hcs⟩ := hasBasedRootDatum_leviPinning hH hR hl
  obtain ⟨d, hd, hds⟩ := hasBasedRootDatum_leviPinning hHd hRd hm
  have hs : ∀ i ∈ b.support, l (R.root i) = 0 ↔ m (R.coroot i) = 0 := fun i hi => by
    refine hlm _ (hR.image_support ▸ Set.mem_image_of_mem _ hi) (R.coroot i) ?_
    convert! hR.isCoroot i using 1
    exact AddMonoidHom.ext fun x => (hev x (R.coroot i)).symm
  have h₁ : ∀ i, l (R.root i) = 0 → m (R.coroot i) = 0 := fun i hi => by
    have h := c.coroot_mem_span_int ⟨i, hi⟩
    refine (Submodule.span_le (p := LinearMap.ker m.toIntLinearMap)).2 ?_ h
    rintro _ ⟨j, hj, rfl⟩
    exact (hs j.1 ((hcs j).1 hj)).1 j.2
  have h₂ : ∀ i, m (R.coroot i) = 0 → l (R.root i) = 0 := fun i hi => by
    have h := d.coroot_mem_span_int ⟨i, hi⟩
    refine (Submodule.span_le (p := LinearMap.ker l.toIntLinearMap)).2 ?_ h
    rintro _ ⟨j, hj, rfl⟩
    exact (hs j.1 ((hds j).1 hj)).2 j.2
  refine ⟨{i // l (R.root i) = 0}, inferInstance, leviDatum R l, c, hev, hc, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hd.range_root
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, h₁ i.1 i.2⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.1, h₂ i.1 i.2⟩, hi⟩⟩
  · exact fun i => hd.isCoroot ⟨i.1, h₁ i.1 i.2⟩
  · refine Eq.trans ?_ hd.image_support
    ext x
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i.1, h₁ i.1 i.2⟩, (hds _).2 ((hcs i).1 hi), h⟩,
      fun ⟨i, hi, h⟩ => ⟨⟨i.1, h₂ i.1 i.2⟩, (hcs _).2 ((hds i).1 hi), h⟩⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **Every dominant one-parameter group has a dual one**, dominant for the dual group and with the
same simple roots on which it vanishes. -/
theorem exists_isDominant_dual (hHd : IsReductive k Hd) (h : P.IsDual Pd) (hl : P.IsDominant l) :
    ∃ m : Module.Dual ℤ X →+ ℤ, Pd.IsDominant m ∧
      ∀ α ∈ P.simpleRoots, ∀ c : Module.Dual ℤ X, P.IsCoroot α c.toAddMonoidHom →
        (l α = 0 ↔ m c = 0) := by
  classical
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := h
  have := Fintype.ofFinite ι
  let m : Module.Dual ℤ X →+ ℤ := AddMonoidHom.mk' (fun c => ∑ i, l (R.root i) * c (R.root i))
    fun c d => by simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  have hm : ∀ j, 2 * m (R.coroot j) = l (R.root j) * ∑ i, R.coroot j (R.root i) ^ 2 :=
    two_mul_sum_apply_coroot hev l
  have hpos : ∀ j, 0 < ∑ i, R.coroot j (R.root i) ^ 2 := fun j =>
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by
      rw [show R.coroot j (R.root j) = 2 from (hev _ _).symm.trans (R.root_coroot_two j)]
      norm_num⟩
  refine ⟨m, fun β hβ => ?_, fun α hα c hc => ?_⟩
  · obtain ⟨ι₀, _, R₀, -, hred, ⟨F₀⟩⟩ := hHd.exists_rootDecomposition Pd.torus_surjective
      fun ξ hξ => IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero Pd.torus_surjective
        Pd.isMaximalTorus hHd hξ
    obtain ⟨F⟩ := F₀.exists_ofHasBasedRootDatum hRd
    obtain ⟨b₀, -, hb₀⟩ := F₀.exists_hasBasedRootDatum
    have : R.flip.IsReduced := hb₀.isReduced hRd hred
    obtain ⟨d, hborel, hd⟩ := F.exists_hasBasedRootDatum
    obtain ⟨i, hi, rfl⟩ := F.positiveRoots_eq hborel ▸ hβ
    have hs : ∀ j ∈ d.support, 0 ≤ m (R.coroot j) := fun j hj => by
      obtain ⟨j', hj', h⟩ := (hd.image_support.trans hRd.image_support.symm) ▸
        Set.mem_image_of_mem R.flip.root hj
      obtain rfl := R.flip.root.injective h
      have h1 : 0 ≤ l (R.root j') :=
        hl _ (hR.image_support ▸ Set.mem_image_of_mem R.root hj' : R.root j' ∈ P.simpleRoots).1
      have h2 := mul_nonneg h1 (hpos j').le
      rw [← hm] at h2
      omega
    refine hi.induction_on_add (p := fun i => 0 ≤ m (R.coroot i)) hs fun i j n hn hi hj => ?_
    have : R.coroot n = R.coroot i + R.coroot j := hn
    rw [this, map_add]
    exact add_nonneg hi (hs j hj)
  · obtain ⟨j, hj, rfl⟩ := hR.image_support.symm ▸ hα
    have h1 := (hR.isCoroot j).unique P.toBorelTorus hc
    obtain rfl : R.coroot j = c := LinearMap.ext fun x =>
      (hev x _).symm.trans (DFunLike.congr_fun h1 x)
    have h2 := hm j
    have h3 := (hpos j).ne'
    constructor
    · intro h
      rw [h, zero_mul] at h2
      omega
    · intro h
      rw [h, mul_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right h3

end Dual

end MainEquivalence

end
