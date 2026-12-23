import Canon.Lemmas.PDG.Derived.PropertyP

/-!
# Twisted sums of shifts of the algebra

The direct sum of shifts `A{s i}` of a p-DG algebra becomes another p-DG module when the
differentials of the generators are changed (`PDG.Mod.twistedSum`). It has property (P) when the
generators have ranks that the differential lowers (`PDG.Mod.hasPropertyP_twistedSum`).
-/

noncomputable section

open CategoryTheory Finset DirectSum TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- In characteristic `p` the `p`-th power of an operator that obeys the Leibniz rule is linear over
the algebra. -/
theorem pow_smul_of_leibniz [Fact p.Prime] [CharP k p] {X : Type*} [AddCommGroup X]
    [Module A.carrier X] [Module k X] [IsScalarTower k A.carrier X] {D : Module.End k X}
    (hD : ∀ (a : A.carrier) x, D (a • x) = A.d a • x + a • D x) (a : A.carrier) (x : X) :
    (D ^ p) (a • x) = a • (D ^ p) x := by
  let U : Module.End k (A.carrier ⊗[k] X) := TensorProduct.map A.d LinearMap.id
  let V : Module.End k (A.carrier ⊗[k] X) := TensorProduct.map LinearMap.id D
  let μ : A.carrier ⊗[k] X →ₗ[k] X := TensorProduct.lift (Algebra.lsmul k k X).toLinearMap
  have hμ : D.comp μ = μ.comp (U + V) := TensorProduct.ext' fun a x => by
    simp [μ, U, V, hD]
  have hμn : ∀ n : ℕ, (D ^ n).comp μ = μ.comp ((U + V) ^ n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (D ^ n).comp (D.comp μ) = (μ.comp ((U + V) ^ n)).comp (U + V)
      rw [hμ, ← ih]
      rfl
  have hUV : (U + V) ^ p = V ^ p := by
    obtain ⟨r, hr⟩ := (show Commute U V from TensorProduct.ext' fun _ _ => rfl)
      |>.exists_add_pow_prime_eq (Fact.out : p.Prime)
    rw [hr, ← map_natCast (algebraMap k (Module.End k (A.carrier ⊗[k] X))) p,
      CharP.cast_eq_zero, map_zero, TensorProduct.map_pow, A.isPDGAlgebra.pow_eq_zero,
      TensorProduct.map_zero_left]
    simp
  have := LinearMap.congr_fun (hμn p) (a ⊗ₜ[k] x)
  rw [hUV, TensorProduct.map_pow] at this
  simpa [μ] using this

namespace Mod

/-- A submodule stable under the differential and spanned by homogeneous elements, as a p-DG
module. -/
abbrev ofSubmodule (M : Mod A) (N : Submodule A.carrier M.carrier) (hd : ∀ x ∈ N, M.d x ∈ N)
    (hN : ∀ x ∈ N, x ∈ ⨆ i, M.grading i ⊓ N.restrictScalars k) : Mod A where
  carrier := N
  grading i := (M.grading i).comap (N.subtype.restrictScalars k)
  d := (M.d.restrict (p := N.restrictScalars k) (q := N.restrictScalars k) hd)
  isInternal := by
    classical
    have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun i => Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext ?_)
      (Submodule.eq_top_iff'.2 fun x => ?_)
    · refine Submodule.disjoint_def.1 (hM.1 i) _ hx ?_
      have hle : (⨆ (j) (_ : j ≠ i), (M.grading j).comap (N.subtype.restrictScalars k)) ≤
          (⨆ (j) (_ : j ≠ i), M.grading j).comap (N.subtype.restrictScalars k) :=
        iSup₂_le fun j hj y hy => le_iSup₂ (f := fun j (_ : j ≠ i) => M.grading j) j hj hy
      exact hle hx'
    · obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hN x x.2)
      have hx : x = ∑ i ∈ v.support, (⟨v i, (hv i).2⟩ : N) := by
        ext
        simpa [Finsupp.sum] using hsum.symm
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hv i).1
  smul_mem i j a m ha hm := M.smul_mem ha hm
  map_mem i m hm := M.map_mem i _ hm
  leibniz a m := Subtype.ext (M.leibniz a m)
  pow_eq_zero := LinearMap.ext fun x => Subtype.ext <|
    (congrArg Subtype.val (LinearMap.congr_fun
      (Module.End.pow_restrict (p := N.restrictScalars k) p hd) x)).trans
        (LinearMap.congr_fun M.pow_eq_zero x.1)

section Submodule

variable {M : Mod A} {N N' : Submodule A.carrier M.carrier} {hd : ∀ x ∈ N, M.d x ∈ N}
  {hN : ∀ x ∈ N, x ∈ ⨆ i, M.grading i ⊓ N.restrictScalars k} {hd' : ∀ x ∈ N', M.d x ∈ N'}
  {hN' : ∀ x ∈ N', x ∈ ⨆ i, M.grading i ⊓ N'.restrictScalars k}

/-- The inclusion of a submodule. -/
def ofSubmoduleι : ofSubmodule M N hd hN ⟶ M :=
  ⟨N.subtype, fun _ _ h => h, fun _ => rfl⟩

/-- The inclusion of a submodule into a larger one. -/
def ofSubmoduleMap (h : N ≤ N') : ofSubmodule M N hd hN ⟶ ofSubmodule M N' hd' hN' :=
  ⟨Submodule.inclusion h, fun _ _ h => h, fun _ => rfl⟩

end Submodule

variable {I : Type u} (s : I → ℤ) (θ : I → (shiftSum A s).carrier)

/-- The differential of a sum of shifts of the algebra with `θ i` added on the `i`-th generator. -/
def twistedD : Module.End k (shiftSum A s).carrier :=
  (shiftSum A s).d + (genDesc s θ).restrictScalars k

/-- The twisted differential obeys the Leibniz rule. -/
theorem twistedD_smul (a : A.carrier) (m : (shiftSum A s).carrier) :
    twistedD s θ (a • m) = A.d a • m + a • twistedD s θ m := by
  change (shiftSum A s).d (a • m) + genDesc s θ (a • m) =
    A.d a • m + a • ((shiftSum A s).d m + genDesc s θ m)
  rw [(shiftSum A s).leibniz, map_smul, smul_add, add_assoc]

/-- The twisted differential of a generator. -/
theorem twistedD_gen (i : I) : twistedD s θ (gen i) = θ i := by
  change (shiftSum A s).d (gen i) + genDesc s θ (gen i) = θ i
  rw [d_gen, genDesc_gen, zero_add]

/-- The sum of the modules `A{s i}` with the differential changed so that it sends the generator
of the `i`-th summand to `θ i`. -/
abbrev twistedSum [Fact p.Prime] [CharP k p] (hθ : ∀ i, θ i ∈ (shiftSum A s).grading (s i + δ))
    (hp : ∀ i, (twistedD s θ ^ p) (gen i) = 0) : Mod A where
  carrier := (shiftSum A s).carrier
  grading := (shiftSum A s).grading
  d := twistedD s θ
  isInternal := (shiftSum A s).isInternal
  smul_mem := (shiftSum A s).smul_mem
  map_mem i m hm := add_mem ((shiftSum A s).map_mem i m hm) (genDesc_mem hθ hm)
  leibniz := twistedD_smul s θ
  pow_eq_zero := LinearMap.ext fun m => LinearMap.congr_fun (gen_ext (X := shiftSum A s)
    (f := { toFun := twistedD s θ ^ p
            map_add' := map_add _
            map_smul' := pow_smul_of_leibniz (twistedD_smul s θ) }) (g := 0) hp) m

/-- A sum of homogeneous elements of a submodule stays one after the action of the algebra. -/
theorem smul_mem_iSup_grading_inf (M : Mod A) (N : Submodule A.carrier M.carrier) (a : A.carrier)
    {x : M.carrier} (hx : x ∈ ⨆ i, M.grading i ⊓ N.restrictScalars k) :
    a • x ∈ ⨆ i, M.grading i ⊓ N.restrictScalars k := by
  have ha : a ∈ ⨆ i, A.grading i := A.isPDGAlgebra.isInternal.submodule_iSup_eq_top ▸ trivial
  induction ha using Submodule.iSup_induction' with
  | mem i a ha =>
    induction hx using Submodule.iSup_induction' with
    | mem l x hx =>
      exact Submodule.mem_iSup_of_mem (i + l) ⟨M.smul_mem ha hx.1, N.smul_mem a hx.2⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb

section Rank

variable (rk : I → ℕ)

/-- The submodule generated by the generators of rank less than `r`. -/
def rankSpan (r : ℕ) : Submodule A.carrier (shiftSum A s).carrier :=
  Submodule.span A.carrier (gen '' {i | rk i < r})

variable {rk}

/-- A generator lies in the submodules of higher rank. -/
theorem gen_mem_rankSpan {i : I} {r : ℕ} (h : rk i < r) : gen i ∈ rankSpan (A := A) s rk r :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- The submodules of the filtration by rank increase. -/
theorem rankSpan_mono {r t : ℕ} (h : r ≤ t) : rankSpan (A := A) s rk r ≤ rankSpan s rk t :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

/-- The submodules of the filtration by rank are spanned by homogeneous elements. -/
theorem rankSpan_le {r : ℕ} {x : (shiftSum A s).carrier} (hx : x ∈ rankSpan s rk r) :
    x ∈ ⨆ i, (shiftSum A s).grading i ⊓ (rankSpan s rk r).restrictScalars k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem (s i) ⟨gen_mem i, gen_mem_rankSpan s hi⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_iSup_grading_inf _ _ a hx

variable {θ}

/-- The submodules of the filtration by rank are stable under the twisted differential, if that
lowers the rank of the generators. -/
theorem twistedD_mem_rankSpan (hrk : ∀ i, θ i ∈ rankSpan s rk (rk i)) {r : ℕ}
    {x : (shiftSum A s).carrier} (hx : x ∈ rankSpan s rk r) : twistedD s θ x ∈ rankSpan s rk r := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [twistedD_gen]
    exact rankSpan_mono s (le_of_lt hi) (hrk i)
  | zero => exact (map_zero (twistedD s θ)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (twistedD s θ) x y).symm ▸ add_mem hx hy
  | smul a x hx' hx =>
    rw [twistedD_smul]
    exact add_mem (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hx)

open scoped Classical in
/-- **A twisted sum of shifts of the algebra has property (P)** if the generators have ranks that
the differential lowers. -/
theorem hasPropertyP_twistedSum [Fact p.Prime] [CharP k p]
    (hθ : ∀ i, θ i ∈ (shiftSum A s).grading (s i + δ)) (hp : ∀ i, (twistedD s θ ^ p) (gen i) = 0)
    (hrk : ∀ i, θ i ∈ rankSpan s rk (rk i)) : (twistedSum s θ hθ hp).HasPropertyP := by
  let P := twistedSum s θ hθ hp
  let F : ℕ → Mod A := fun r => ofSubmodule P (rankSpan s rk r)
    (fun x hx => twistedD_mem_rankSpan s hrk hx) (fun x hx => rankSpan_le s hx)
  refine ⟨F, fun r => ofSubmoduleMap (rankSpan_mono s r.le_succ), fun r => ofSubmoduleι, ?_,
    fun r => Subtype.val_injective, fun r => rfl, fun x => ?_, fun r => ?_⟩
  · have h0 : rankSpan (A := A) s rk 0 = ⊥ := by simp [rankSpan]
    exact (Submodule.subsingleton_iff_eq_bot).2 h0
  · have hx : x ∈ Submodule.span A.carrier (Set.range (gen (A := A) (s := s))) :=
      (span_range_gen (A := A) (s := s)).ge trivial
    suffices ∃ r, x ∈ rankSpan s rk r from this.imp fun r h => ⟨⟨x, h⟩, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨rk i + 1, gen_mem_rankSpan s (Nat.lt_succ_self _)⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨max r t, add_mem (rankSpan_mono s (le_max_left _ _) hr)
        (rankSpan_mono s (le_max_right _ _) ht)⟩
    | smul a x _ hx => exact hx.imp fun r hr => Submodule.smul_mem _ a hr
  · let s' : {i // rk i = r} → ℤ := fun i => s i
    let Q : (shiftSum A s).carrier →ₗ[A.carrier] (shiftSum A s').carrier :=
      genDesc s fun i => if h : rk i = r then gen ⟨i, h⟩ else 0
    let ψ : (shiftSum A s').carrier →ₗ[A.carrier] (shiftSum A s).carrier :=
      genDesc s' fun i => gen i.1
    have hQ : ∀ i, Q (gen i) = if h : rk i = r then gen ⟨i, h⟩ else 0 := genDesc_gen _
    have hψ : ∀ i, ψ (gen i) = gen i.1 := genDesc_gen _
    have hQψ : ∀ y, Q (ψ y) = y := LinearMap.congr_fun
      (gen_ext (f := Q.comp ψ) (g := LinearMap.id) fun i =>
        (congrArg Q (hψ i)).trans ((hQ i.1).trans (dif_pos i.2)))
    have hψr : ∀ y, ψ y ∈ rankSpan s rk (r + 1) := fun y => by
      have h : (Submodule.span A.carrier (Set.range gen)).map ψ ≤ rankSpan s rk (r + 1) :=
        (Submodule.map_span_le _ _ _).2 (by
          rintro _ ⟨i, rfl⟩
          rw [hψ]
          exact gen_mem_rankSpan s (by rw [i.2]; exact r.lt_succ_self))
      exact h ⟨y, (span_range_gen (A := A) (s := s')).ge trivial, rfl⟩
    have hQ0 : ∀ x ∈ rankSpan s rk r, Q x = 0 := fun x hx =>
      (Submodule.span_le (p := LinearMap.ker Q)).2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact (hQ i).trans (dif_neg (ne_of_lt hi))) hx
    have hsub : ∀ x ∈ rankSpan s rk (r + 1), x - ψ (Q x) ∈ rankSpan s rk r := fun x hx =>
      Submodule.mem_comap.1 <| (Submodule.span_le
        (p := (rankSpan s rk r).comap (LinearMap.id - ψ.comp Q))).2 (by
        rintro _ ⟨i, hi, rfl⟩
        change gen i - ψ (Q (gen i)) ∈ rankSpan s rk r
        rw [hQ]
        split_ifs with h
        · rw [hψ, sub_self]
          exact zero_mem _
        · rw [map_zero, sub_zero]
          exact gen_mem_rankSpan s (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) h)) hx
    refine ⟨_, s', ⟨Q.comp (rankSpan s rk (r + 1)).subtype, fun e x hx => ?_, fun x => ?_⟩,
      fun y => ⟨⟨ψ y, hψr y⟩, hQψ y⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · refine genDesc_mem_zero (fun i => ?_) hx
      split_ifs with h
      · exact gen_mem (⟨i, h⟩ : {i // rk i = r})
      · exact zero_mem _
    · have h : ∀ x ∈ rankSpan s rk (r + 1), Q (twistedD s θ x) = (shiftSum A s').d (Q x) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := hx
          rw [twistedD_gen, hQ0 _ (rankSpan_mono s (Nat.lt_succ_iff.1 hi) (hrk i)), hQ]
          split_ifs with h
          · exact (d_gen (A := A) (s := s') ⟨i, h⟩).symm
          · exact (map_zero (shiftSum A s').d).symm
        | zero => simp
        | add x y _ _ hx hy => simp only [map_add, hx, hy]
        | smul a x _ hx =>
          rw [twistedD_smul, map_add, map_smul, map_smul, map_smul, hx, (shiftSum A s').leibniz]
      exact h x.1 x.2
    · have h := hsub x.1 x.2
      rw [show Q x.1 = 0 from hx, map_zero, sub_zero] at h
      exact ⟨⟨x.1, h⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact hQ0 x.1 x.2

end Rank

end Mod

end PDG
