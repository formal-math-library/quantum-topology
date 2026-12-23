/-
Braids of equally directed parallels and the colimit of the cables.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction
import Canon.Lemmas.Lasagna.CabledHomology.Homogeneous
import Canon.Models.StraightBraid
import Canon.FurtherNotions.CableColimit

/-!
# Braids of equally directed parallels suffice

Every permutation of equally directed parallels is that of a braid in which the parallels of either
direction keep to their half of the disc.  So where the cable braids act through the permutations,
these braids determine the action, and the colimit of the cables is their cabled homology.

## Main results

* `FurtherNotions.exists_keepsSides_perm`: the braids of equally directed parallels have all
  permutations.
* `FurtherNotions.existsUnique_isParallelAction`: there is one action of the permutations.
* `FurtherNotions.isInternal_part`: the colimit is the direct sum of its parts.
* `FurtherNotions.exists_cableColimit_equiv`: the colimit of the cables is the cabled homology, with the
  bidegrees of its classes.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

open IsParallelAction (KeepsSides)

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A parallel directed like its component lies in the right half of the disc, any other one in the
left half. -/
theorem direction_mul_re_point_pos (a : Strand k) : 0 < a.direction * a.point.re := by
  obtain ⟨i, j | j⟩ := a <;> simp [Strand.direction, Strand.point, Strand.copyRadius_pos]

/-- Every permutation of equally directed parallels is that of a braid of these parallels: they
move along straight lines of the real axis, lifted to different heights. -/
theorem exists_keepsSides_perm (σ : CablePerm k) :
    ∃ b : CableBraid k, KeepsSides b ∧ b.perm = σ := by
  obtain ⟨R, hR, hle⟩ := exists_norm_point_le (k := k)
  have hpt : ∀ a : Strand k, a.point = a.point.re := by
    rintro ⟨i, j | j⟩ <;> simp [Strand.point]
  obtain ⟨h, hinj, hh⟩ : ∃ h : Strand k → ℝ,
      Function.Injective h ∧ ∀ a, h a ∈ Set.Ioo 0 (1 - R) :=
    haveI := (Set.Ioo_infinite (sub_pos.2 hR)).to_subtype
    let f := (Fintype.equivFin (Strand k)).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding (Set.Ioo 0 (1 - R))))
    ⟨fun a => f a, Subtype.val_injective.comp f.injective, fun a => (f a).2⟩
  let u : ℝ → ℝ := fun ρ => 2 * ρ - 1
  let x : Strand k → ℝ → ℝ := fun a ρ =>
    (1 - u ρ) * a.point.re + u ρ * (σ.onStrands a).point.re
  let y : Strand k → ℝ → ℝ := fun a ρ => h a * (u ρ * (1 - u ρ))
  let γ : Strand k → ℝ → ℂ := fun a ρ => x a ρ + y a ρ * Complex.I
  have hre : ∀ a ρ, (γ a ρ).re = x a ρ := fun a ρ => by simp [γ]
  have hγ : ∀ a ρ, (γ a ρ).im = y a ρ := fun a ρ => by simp [γ]
  have hu : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, u ρ ∈ Set.Icc (0 : ℝ) 1 := fun ρ hρ =>
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  refine ⟨⟨σ, γ, fun a => ?_, fun a => ⟨?_, ?_⟩, fun a ρ hρ => ?_, fun a b ρ hρ hab he => ?_⟩,
    fun a ρ hρ => ?_, rfl⟩
  · exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (x a))).add
      ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (y a))).mul contDiff_const)
  · rw [hpt]; norm_num [γ, x, y, u]
  · rw [hpt]; norm_num [γ, x, y, u]
  · obtain ⟨h0, h1⟩ := hu ρ hρ
    have hR' : ∀ b : Strand k, |b.point.re| ≤ R := fun b =>
      (Complex.abs_re_le_norm _).trans (hle b)
    have hx : |x a ρ| ≤ R := by
      have h2 := abs_le.1 (hR' a)
      have h3 := abs_le.1 (hR' (σ.onStrands a))
      exact abs_le.2 ⟨by simp only [x]; nlinarith, by simp only [x]; nlinarith⟩
    have hy : |y a ρ| < 1 - R := by
      have h4 := hh a
      rw [abs_of_nonneg (mul_nonneg h4.1.le (mul_nonneg h0 (sub_nonneg.2 h1)))]
      exact (mul_le_of_le_one_right h4.1.le (by nlinarith)).trans_lt h4.2
    have := Complex.norm_le_abs_re_add_abs_im (γ a ρ)
    rw [hre, hγ] at this
    linarith
  · have h1 : x a ρ = x b ρ := by rw [← hre, ← hre, he]
    have h2 : h a * (u ρ * (1 - u ρ)) = h b * (u ρ * (1 - u ρ)) := by
      simpa only [hγ] using congrArg Complex.im he
    by_cases h0 : u ρ * (1 - u ρ) = 0
    · rcases mul_eq_zero.1 h0 with h3 | h3
      · simp only [x, h3, sub_zero, one_mul, zero_mul, add_zero] at h1
        exact Strand.point_injective hab (by rw [hpt a, hpt b, h1])
      · simp only [x, ← sub_eq_zero.1 h3, sub_self, one_mul, zero_mul, zero_add] at h1
        refine σ.onStrands.injective (Strand.point_injective ?_ (by rw [hpt, h1, ← hpt]))
        rw [(BraidShell.onStrands_fst σ a).1, (BraidShell.onStrands_fst σ b).1, hab]
    · exact hinj (mul_right_cancel₀ h0 h2)
  · obtain ⟨h0, h1⟩ := hu ρ hρ
    have h2 := direction_mul_re_point_pos a
    have h3 := direction_mul_re_point_pos (σ.onStrands a)
    rw [(BraidShell.onStrands_fst σ a).2] at h3
    show 0 < a.direction * (γ a ρ).re
    rw [hre]
    have : a.direction * x a ρ = (1 - u ρ) * (a.direction * a.point.re) +
        u ρ * (a.direction * (σ.onStrands a).point.re) := by simp only [x]; ring
    rw [this]
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]; linarith
    · have := mul_nonneg (sub_nonneg.2 h1) h2.le
      have := mul_pos h4 h3
      linarith

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

/-- A braid with at most one strand for each component acts as the identity. -/
theorem evaluate_isBraid_of_single {R : Type*} [CommRing R] {N : ℕ} (A : Theory R N)
    (hk : ∀ a c : Strand k, a.1 = c.1 → a = c) {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => A.space (cable T k) p) d v := by
  obtain ⟨σ, γ, h⟩ := b
  obtain rfl : σ = 1 := funext fun i => Prod.ext
    (Equiv.ext fun j => by simpa using hk ⟨i, .inl ((σ i).1 j)⟩ ⟨i, .inl j⟩ rfl)
    (Equiv.ext fun j => by simpa using hk ⟨i, .inr ((σ i).2 j)⟩ ⟨i, .inr j⟩ rfl)
  have hq : Path.Homotopic.Quotient.mk h.toPath =
      Path.Homotopic.Quotient.refl (1 : CablePerm k).conf :=
    h.mk_eq_of_segments fun u s => ⟨fun a => mem_ball_zero_iff.1
      ((convex_ball (0 : ℂ) 1).add_smul_sub_mem (mem_ball_zero_iff.2 ((h.toPath u).2.1 a))
        (mem_ball_zero_iff.2 ((1 : CablePerm k).conf.2.1 a)) s.2), fun a c hac _ => hk a c hac⟩
  exact (Theory.diagramValue_eq_classMap h hq hE.isBraidDiagram d v).trans
    (congrArg _ (LinearMap.congr_fun (Theory.classMap_refl d) v))

/-- Where the cable braids act through the permutations, there is one action of the permutations by
the braids of equally directed parallels. -/
theorem existsUnique_isParallelAction {R : Type} [CommRing R] {N : ℕ}
    {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
    (hK : K.1.FactorsThroughSymmetricGroups T k) : ∃! ρ, IsParallelAction K T k ρ := by
  obtain ⟨ρ, hρ⟩ := hK
  refine ⟨ρ, fun σ => ⟨exists_keepsSides_perm σ, fun b _ hb => ⟨exists_diagram_isBraid T b,
    hb ▸ hρ b⟩⟩, fun ρ' h => ?_⟩
  ext σ d v
  obtain ⟨b, hb', hb⟩ := exists_keepsSides_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  exact DirectSum.of_injective d
    ((((h σ).2 b hb' hb).2 E hE d v).symm.trans (hb ▸ hρ b E hE d v))

section Colimit

variable {R : Type*} [CommRing R] {N : ℕ} (A : Theory R N) (T : Knot.Tube L)

/-- The relations are homogeneous, so the colimit is the direct sum of its parts. -/
theorem isInternal_part (J : Finset (Fin m)) (α : Fin m → ℤ) :
    DirectSum.IsInternal (cableColimit.part A T J α) := by
  let S := Submodule.span R (cableColimit.relators A T J α)
  let deg : cableColimit.Index J α × (ℤ × ℤ) → ℤ × ℤ := fun q =>
    q.2 + (0, (1 - (N : ℤ)) * ∑ i ∈ Jᶜ, ((q.1.1.1 i : ℤ) + q.1.1.2 i))
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun p => ?_, ?_⟩
  · -- the projection onto the bidegree `p`
    let π : cableColimit.Sum A T J α →ₗ[R] cableColimit.Sum A T J α :=
      DirectSum.toModule R _ _ fun q => if deg q = p then
        DirectSum.lof R (cableColimit.Index J α × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2) q
      else 0
    have hπ : ∀ k d v, π (cableColimit.of A T k d v) =
        if deg (k, d) = p then cableColimit.of A T k d v else 0 := fun k d v => by
      refine (DirectSum.toModule_lof R (M := fun q : cableColimit.Index J α × (ℤ × ℤ) =>
        A.space (cable T q.1.1) q.2) (k, d) v).trans ?_
      split_ifs <;> rfl
    have hpair : ∀ k k' d d' v v', deg (k, d) = deg (k', d') →
        cableColimit.of A T k d v - cableColimit.of A T k' d' v' ∈ S →
          π (cableColimit.of A T k d v - cableColimit.of A T k' d' v') ∈ S := by
      intro k k' d d' v v' he hr
      rw [map_sub, hπ, hπ, ← he]
      split_ifs
      · exact hr
      · simp
    have hS : S ≤ S.comap π := by
      refine Submodule.span_le.2 fun r hr => ?_
      have hrS : r ∈ S := Submodule.subset_span hr
      rcases hr with ⟨k, b, E, d, v, -, hE, rfl⟩ |
        ⟨k, i, hi, E, d, v, hE, ⟨x, -, rfl⟩ | ⟨j, x, -, rfl⟩⟩
      · refine hpair _ _ _ _ _ _ ?_ hrS
        simp [deg, Surface.degree, hE.eulerCharacteristic_eq]
      · refine hpair _ _ _ _ _ _ ?_ hrS
        have hsum : ∑ j ∈ Jᶜ, (((k.addPair hi).1.1 j : ℤ) + (k.addPair hi).1.2 j) =
            ∑ j ∈ Jᶜ, ((k.1.1 j : ℤ) + k.1.2 j) + 2 := by
          simp [cableColimit.Index.addPair, Lasagna.addPair, Finset.sum_add_distrib,
            Pi.single_apply, hi]
          ring
        refine Prod.ext ?_ ?_
        · simp [deg, Surface.degree, Fintype.sum_option]
        · simp only [deg, Surface.degree, hE.eulerCharacteristic_eq, hsum, Prod.snd_add,
            Fintype.sum_option, Fintype.univ_ofSubsingleton, Finset.sum_singleton,
            Option.elim_none, Option.elim_some]
          ring
      · rw [SetLike.mem_coe, Submodule.mem_comap]
        refine (congrArg (· ∈ S) (hπ (k.addPair hi) _ _)).mpr ?_
        split_ifs
        · exact hrS
        · exact S.zero_mem
    have hq : ∀ x, S.mapQ S π hS (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π x) :=
      fun x => S.mapQ_apply S π _
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hfix : cableColimit.part A T J α p ≤ LinearMap.eqLocus (S.mapQ S π hS) LinearMap.id :=
      Submodule.span_le.2 fun y ⟨k, d, v, hd, hy⟩ => by
        subst hy
        exact (hq _).trans (congrArg _ ((hπ k d v).trans (if_pos hd)))
    have hkill : ⨆ (q) (_ : q ≠ p), cableColimit.part A T J α q ≤ LinearMap.ker (S.mapQ S π hS) :=
      iSup₂_le fun q hqp => Submodule.span_le.2 fun y ⟨k, d, v, hd, hy⟩ => by
        subst hy
        refine (hq _).trans ((congrArg Submodule.Quotient.mk ((hπ k d v).trans
          (if_neg fun h => hqp (hd.symm.trans h)))).trans (Submodule.Quotient.mk_zero _))
    exact (hfix hx).symm.trans (hkill hx')
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of q v =>
      exact Submodule.mem_iSup_of_mem (deg q) (Submodule.subset_span ⟨q.1, q.2, v, rfl, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)

variable {J : Finset (Fin m)} {α β : Fin m → ℤ}

/-- The relations of the colimit hold in the cabled homology. -/
theorem exists_colimit_map
    (h : ∀ (k : cableColimit.Index J α) i, (k.1.1 i : ℤ) - k.1.2 i = β i) :
    ∃ g : (cableColimit.Sum A T J α ⧸ Submodule.span R (cableColimit.relators A T J α)) →ₗ[R]
        CabledHomology A T β,
      ∀ k d v, g (Submodule.Quotient.mk (cableColimit.of A T k d v)) =
        CabledHomology.mk k.1 (h k) d v := by
  let G : cableColimit.Sum A T J α →ₗ[R] CabledHomology A T β := DirectSum.toModule R _ _ fun q =>
    (Submodule.mkQ (Submodule.span R (cabledRelators A T β))).comp
      (DirectSum.lof R (Multiplicity β × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2)
        (⟨q.1.1, h q.1⟩, q.2))
  have hG : ∀ k d v, G (cableColimit.of A T k d v) = CabledHomology.mk k.1 (h k) d v := fun k d v =>
    DirectSum.toModule_lof R (M := fun q : cableColimit.Index J α × (ℤ × ℤ) =>
      A.space (cable T q.1.1) q.2) (k, d) v
  have hS : ∀ r ∈ cabledRelators A T β, (Submodule.Quotient.mk r : CabledHomology A T β) = 0 :=
    fun r hr => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)
  refine ⟨Submodule.liftQ _ G (Submodule.span_le.2 ?_), hG⟩
  rintro r (⟨k, b, E, d, v, -, hE, rfl⟩ |
    ⟨k, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
  · exact (map_sub G _ _).trans ((congrArg₂ (· - ·) (hG _ _ _) (hG _ _ _)).trans
      (hS _ (Or.inl ⟨⟨k.1, h k⟩, b, E, d, v, hE, rfl⟩)))
  · exact (map_sub G _ _).trans ((congrArg₂ (· - ·) (hG _ _ _) (hG _ _ _)).trans
      (hS _ (Or.inr (Or.inl ⟨⟨k.1, h k⟩, i, E, x, d, v, hx, hE, rfl⟩))))
  · exact (hG _ _ _).trans (hS _ (Or.inr (Or.inr ⟨⟨k.1, h k⟩, i, E, j, x, d, v, hj, hE, rfl⟩)))

/-- Without a link in the boundary, and where the cable braids act through the permutations, the
colimit is the cabled homology. -/
theorem exists_colimit_equiv
    (hA : ∀ c : Multiplicity α, A.FactorsThroughSymmetricGroups T c.1) :
    ∃ f : (cableColimit.Sum A T ∅ α ⧸ Submodule.span R (cableColimit.relators A T ∅ α)) ≃ₗ[R]
        CabledHomology A T α,
      (∀ k hk d v, f (Submodule.Quotient.mk (cableColimit.of A T k d v)) =
        CabledHomology.mk k.1 hk d v) ∧
      ∀ p, (cableColimit.part A T ∅ α p).map f.toLinearMap =
        CabledHomology.gradedPiece A T α p := by
  let S := Submodule.span R (cableColimit.relators A T ∅ α)
  have hk : ∀ (k : cableColimit.Index ∅ α) i, (k.1.1 i : ℤ) - k.1.2 i = α i := fun k i =>
    k.2.2 i (Finset.notMem_empty i)
  obtain ⟨g, hg⟩ := exists_colimit_map A T hk
  let e : Multiplicity α → cableColimit.Index ∅ α := fun c =>
    ⟨c.1, fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => c.2 i⟩
  let G : CableSum A T α →ₗ[R] cableColimit.Sum A T ∅ α ⧸ S := DirectSum.toModule R _ _ fun q =>
    (Submodule.mkQ S).comp (DirectSum.lof R (cableColimit.Index ∅ α × (ℤ × ℤ))
      (fun q => A.space (cable T q.1.1) q.2) (e q.1, q.2))
  have hG : ∀ c d v, G (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
      A.space (cable T q.1.1) q.2) (c, d) v) =
        Submodule.Quotient.mk (cableColimit.of A T (e c) d v) :=
    fun c d v => DirectSum.toModule_lof R (M := fun q : Multiplicity α × (ℤ × ℤ) =>
      A.space (cable T q.1.1) q.2) (c, d) v
  have hS : ∀ r ∈ cableColimit.relators A T ∅ α, (Submodule.Quotient.mk r : _ ⧸ S) = 0 :=
    fun r hr => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)
  have hr : ∀ r ∈ cabledRelators A T α, G r = 0 := by
    rintro r (⟨c, b, E, d, v, hE, rfl⟩ | ⟨c, i, E, x, d, v, hx, hE, rfl⟩ |
      ⟨c, i, E, j, x, d, v, hj, hE, rfl⟩)
    · obtain ⟨ρ, hρ⟩ := hA c
      obtain ⟨b', hb', hb⟩ := exists_keepsSides_perm b.perm
      obtain ⟨E', hE'⟩ := exists_diagram_isBraid T b'
      have h := (hρ b E hE d v).trans (hb ▸ (hρ b' E' hE' d v).symm)
      refine (map_sub G _ _).trans ((congrArg₂ (· - ·) (hG _ _ _) (?_ : _ = Submodule.Quotient.mk
        (cableColimit.of A T (e c) (E'.surface.degree N fun _ => d)
          (A.evaluate E' (fun _ => d) fun _ => v)))).trans
        (hS _ (Or.inl ⟨e c, b', E', d, v, hb', hE', rfl⟩)))
      refine Eq.trans ?_ (hG _ _ _)
      refine congrArg G ?_
      simpa only [DirectSum.toAddMonoid_of] using congrArg (DirectSum.toAddMonoid fun p =>
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (c, p)) h
    · exact (map_sub G _ _).trans ((congrArg₂ (· - ·) (hG _ _ _) (hG (c.addPair i) _ _)).trans
        (hS _ (Or.inr ⟨e c, i, Finset.notMem_empty i, E, d, v, hE, Or.inl ⟨x, hx, rfl⟩⟩)))
    · exact (hG (c.addPair i) _ _).trans
        (hS _ (Or.inr ⟨e c, i, Finset.notMem_empty i, E, d, v, hE, Or.inr ⟨j, x, hj, rfl⟩⟩))
  let g' : CabledHomology A T α →ₗ[R] cableColimit.Sum A T ∅ α ⧸ S :=
    Submodule.liftQ _ G (Submodule.span_le.2 hr)
  have hg' : ∀ c d v, g' (CabledHomology.mk c.1 c.2 d v) =
      Submodule.Quotient.mk (cableColimit.of A T (e c) d v) := hG
  let f : (cableColimit.Sum A T ∅ α ⧸ S) ≃ₗ[R] CabledHomology A T α := LinearEquiv.ofLinearMap g g'
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun q => LinearMap.ext fun v =>
      (congrArg g (hg' q.1 q.2 v)).trans (hg (e q.1) q.2 v)))
    (Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun q => LinearMap.ext fun v =>
      (congrArg g' (hg q.1 q.2 v)).trans (hg' ⟨q.1.1, hk q.1⟩ q.2 v)))
  refine ⟨f, fun k _ => hg k, fun p => ?_⟩
  rw [cableColimit.part, Submodule.map_span]
  refine congrArg (Submodule.span R) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨k, d, v, hd, rfl⟩, rfl⟩
    exact ⟨k.1, hk k, d, v, by simpa using hd, hg k d v⟩
  · rintro ⟨k, hk, d, v, hd, rfl⟩
    exact ⟨_, ⟨e ⟨k, hk⟩, d, v, by simpa using hd, rfl⟩, hg (e ⟨k, hk⟩) d v⟩

end Colimit

/-- Where the cable braids act through the permutations, the colimit of the cables is their cabled
homology, its part of each bidegree going to the piece of this bidegree. -/
theorem exists_cableColimit_equiv {R : Type} [CommRing R] {N : ℕ}
    (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) {α : Fin m → ℤ}
    (hK : ∀ c : Multiplicity α, K.1.FactorsThroughSymmetricGroups T c.1) :
    ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[R] CabledHomology K.1 T α, ∀ p x,
      e (DirectSum.of (fun q => cableColimit K T ∅ α q) p x) ∈
        CabledHomology.gradedPiece K.1 T α p := by
  obtain ⟨f, -, hf⟩ := exists_colimit_equiv K.1 T hK
  let S := cableColimit.part K.1 T ∅ α
  refine ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap S)
    (isInternal_part K.1 T ∅ α)).trans f, fun p x => (hf p).le ⟨x.1, x.2, ?_⟩⟩
  exact (congrArg f (DirectSum.coeLinearMap_of S p x)).symm

end FurtherNotions

end
