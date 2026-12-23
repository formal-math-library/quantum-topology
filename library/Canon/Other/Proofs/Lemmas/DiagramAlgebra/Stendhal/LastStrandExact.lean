import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrand

/-!
# The last strand in the tensor product algebra

For a placement adding the strand `p` at the right end and a triple `z`, the maps of `T^lam` out of
`z` into triples ending in `p` are presented by polynomials in the dot of the new strand with
coefficients in the smaller quotient: one copy for each cycle word taking a strand `p` of `z` to
the end, modulo, when `p` is black, one relation for each copy, from the diagrams in which that
strand first goes to the far left.

## Main statements

* `Canon.Stendhal.AddsLastStrand.exists_evalT_eq`: the copies span.
* `Canon.Stendhal.AddsLastStrand.evalT_eq_zero_iff`: the kernel is that of the relations.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (strandSpan cycleProd shorterSpan)
open TensorProductAlgebra (ofStendhal)

variable {I : Type u}

namespace AddsLastStrand

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)

/-- The lengths of the cycle words that take a strand `p` of `z` to the end. -/
def lengths (_h : AddsLastStrand π p) (z : Triple N L) : Finset ℕ :=
  (Finset.range (KLR.size ν + m + 1)).filter fun d =>
    ¬CrossesRed (KLR.size ν + m) d z ∧
      (cycleTriple (KLR.size ν + m) d z).1.getLast? = some p

lemma le_of_mem_lengths {z : Triple N L} (d : h.lengths z) : (d : ℕ) ≤ KLR.size ν + m :=
  Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 d.2).1)

/-- The strands left when a strand `p` of `z` is taken to the end. -/
def inner (z : Triple N L) (d : h.lengths z) : Triple ν m :=
  (h.exists_extend (Finset.mem_filter.1 d.2).2.2).choose

lemma extend_inner (z : Triple N L) (d : h.lengths z) :
    h.extend (h.inner z d) = cycleTriple (KLR.size ν + m) d z :=
  (h.exists_extend (Finset.mem_filter.1 d.2).2.2).choose_spec

include h

lemma isViolated_extend {w : Triple ν m} (hw : w.IsViolated) : (h.extend w).IsViolated := by
  obtain ⟨i, l, hl⟩ := hw
  exact ⟨i, l ++ [p], by simp [h.extend_val, hl]⟩

lemma isViolated_place : ∀ c w, w.IsViolated → (π.place c w).IsViolated := fun c _ hw => by
  rw [h.eq_context c]
  exact h.isViolated_extend hw

variable {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}

variable (P) in
/-- The diagram of a family of coefficients. -/
def evalB (z : Triple N L) :
    (ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) →ₗ[k] StendhalAlgebra P Λ N :=
  Finsupp.lsum k fun c => ∑ d : h.lengths z,
    (LinearMap.mulRight k
        (x P Λ N (KLR.size ν + m) ^ c * cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z)).comp
      ((π.hom P : StendhalAlgebra P lam ν →ₗ[k] StendhalAlgebra P Λ N).comp (LinearMap.proj d))

lemma evalB_single (z : Triple N L) (c : ℕ) (v : h.lengths z → StendhalAlgebra P lam ν) :
    h.evalB P z (Finsupp.single c v) = ∑ d : h.lengths z, π.hom P (v d) *
      (x P Λ N (KLR.size ν + m) ^ c * cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z) := by
  simp [evalB, mul_assoc]

lemma evalB_eq_sum (z : Triple N L) (F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) :
    h.evalB P z F = ∑ d : h.lengths z, h.attach P (F.mapRange (fun v => v d) rfl) *
      cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG =>
    rw [map_add, hF, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.mapRange_add (fun _ _ => rfl), map_add, add_mul, add_mul]
  | single c v =>
    rw [h.evalB_single]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.mapRange_single, h.attach_single]
    simp only [mul_assoc]

variable (P) in
/-- The coefficient families that are supported on the strands left over and, for a red strand,
constant in the dot. -/
def coeffs (z : Triple N L) :
    Submodule k (ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) where
  carrier :=
    {F | (∀ c d, F c d * e P lam (h.inner z d) = F c d) ∧ (p = none → ∀ c, c ≠ 0 → F c = 0)}
  add_mem' := fun hF hG => ⟨fun c d => by simp [add_mul, hF.1 c d, hG.1 c d],
    fun hp c hc => by simp [hF.2 hp c hc, hG.2 hp c hc]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' := fun a _ hF => ⟨fun c d => by simp [hF.1 c d],
    fun hp c hc => by simp [hF.2 hp c hc]⟩

lemma attach_mul_e_extend (f : ℕ →₀ StendhalAlgebra P lam ν) (w : Triple ν m) :
    h.attach P f * e P Λ (h.extend w) =
      h.attach P (f.mapRange (fun r => r * e P lam w) (zero_mul _)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, add_mul, hf, hg, Finsupp.mapRange_add (fun a b => add_mul a b _),
      map_add]
  | single c r =>
    rw [Finsupp.mapRange_single, h.attach_single, h.attach_single, map_mul, h.hom_e, mul_assoc,
      mul_assoc, ((Commute.pow_left (show Commute (x P Λ N (KLR.size ν + m))
        (e P Λ (h.extend w)) from StendhalAlgebra.x_mul_e P Λ _ _) c)).eq]

/-- The families of coefficients give injectively every diagram. -/
theorem evalB_eq_zero {z : Triple N L} {F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)}
    (hF : F ∈ h.coeffs P z) (h0 : h.evalB P z F = 0) : F = 0 := by
  have hsize : KLR.size ν + m < KLR.size N + L := by have := h.size_eq; omega
  let a : ℕ → StendhalAlgebra P Λ N := fun d =>
    if hd : d ∈ h.lengths z then h.attach P (F.mapRange (fun v => v ⟨d, hd⟩) rfl) else 0
  have ha : ∀ d, a d ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m) := fun d => by
    simp only [a]
    split_ifs
    · rw [h.attach_eq_sum _ subset_rfl]
      exact sum_mem fun c _ => mul_mem (h.hom_mem_strandSpan le_rfl (by
        rw [strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]; trivial))
        (pow_mem (IsCrossingFamily.le_strandSpan _ (x_mem_dotAlgebra _)) c)
    · exact zero_mem _
  have hsum : (∑ d ∈ Finset.range (KLR.size ν + m + 1), a d *
      cycleProd (tau P Λ N) (KLR.size ν + m) d) * e P Λ z = 0 := by
    rw [Finset.sum_mul, ← Finset.sum_subset (s₁ := h.lengths z) (Finset.filter_subset _ _)
      (fun d _ hd => by simp [a, hd]), ← Finset.sum_coe_sort, ← h0, h.evalB_eq_sum]
    exact Finset.sum_congr rfl fun d _ => by simp [a, d.2]
  have hzero : ∀ d : h.lengths z, F.mapRange (fun v => v d) rfl = 0 := fun d => by
    have h2 := mul_e_eq_zero_of_sum_cycleProd_eq_zero hsize a ha z hsum d (h.le_of_mem_lengths d)
      (Finset.mem_filter.1 d.2).2.1
    simp only [a, dif_pos d.2] at h2
    rw [← h.extend_inner z d, h.attach_mul_e_extend] at h2
    have h3 := h.attach_eq_zero (fun hp c hc => by simp [hF.2 hp c hc]) h2
    refine Finsupp.ext fun c => ?_
    have := Finsupp.ext_iff.1 h3 c
    simpa [hF.1 c d] using this
  exact Finsupp.ext fun c => funext fun d => by simpa using Finsupp.ext_iff.1 (hzero d) c

/-- Every diagram has a family of coefficients. -/
theorem exists_evalB_eq (z : Triple N L) (r : StendhalAlgebra P Λ N) :
    ∃ F ∈ h.coeffs P z, h.evalB P z F = π.unit P * r * e P Λ z := by
  have hsize : KLR.size N + L = KLR.size ν + m + 1 := h.size_eq
  obtain ⟨a, ha, hra⟩ := exists_eq_sum_lastCycle hsize r
  have hd : ∀ d : h.lengths z, ∃ f, h.attach P f = a d * e P Λ (h.extend (h.inner z d)) * π.unit P ∧
      (p = none → ∀ c, c ≠ 0 → f c = 0) := fun d =>
    h.exists_attach_eq (mul_mem (ha d)
      (IsCrossingFamily.le_strandSpan _ (e_mem_dotAlgebra _)))
  choose f hf hred using hd
  let g : h.lengths z → ℕ →₀ StendhalAlgebra P lam ν := fun d =>
    (f d).mapRange (fun r => r * e P lam (h.inner z d)) (zero_mul _)
  let F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν) :=
    Finsupp.onFinset (Finset.univ.biUnion fun d => (g d).support) (fun c d => g d c) fun c hc => by
      obtain ⟨d, hd⟩ := Function.ne_iff.1 hc
      exact Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finsupp.mem_support_iff.2 hd⟩
  refine ⟨F, ⟨fun c d => ?_, fun hp c hc => funext fun d => ?_⟩, ?_⟩
  · simp [F, g, mul_assoc, StendhalAlgebra.e_mul_self]
  · simp [F, g, hred d hp c hc]
  have hFd : ∀ d, F.mapRange (fun v => v d) rfl = g d := fun d => Finsupp.ext fun c => by simp [F]
  rw [h.evalB_eq_sum, hra, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_subset (s₁ := h.lengths z) (Finset.filter_subset _ _) fun d hd hd' => ?_,
    ← Finset.sum_coe_sort (h.lengths z)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [hFd, ← h.attach_mul_e_extend, hf, h.extend_inner]
    set t := cycleTriple (KLR.size ν + m) d z
    set W := cycleProd (tau P Λ N) (KLR.size ν + m) d
    have et : π.unit P * e P Λ t = e P Λ t := by
      have := h.unit_mul_e_extend (P := P) (h.inner z d)
      rwa [h.extend_inner] at this
    have hc : W * e P Λ z = e P Λ t * W := cycleProd_mul_e _ _ _
    calc a d * e P Λ t * π.unit P * e P Λ t * W * e P Λ z
        = a d * (e P Λ t * (π.unit P * e P Λ t)) * (W * e P Λ z) := by simp only [mul_assoc]
      _ = a d * (e P Λ t * W) := by
        rw [et, StendhalAlgebra.e_mul_self, hc, mul_assoc (a d), ← mul_assoc (e P Λ t),
          StendhalAlgebra.e_mul_self]
      _ = π.unit P * a d * (W * e P Λ z) := by
        rw [hc, ← (h.commute_unit_of_mem (ha d)).eq, mul_assoc (a d), ← mul_assoc (π.unit P), et]
      _ = _ := by simp only [mul_assoc]
  · rw [← mul_assoc, ← (h.commute_unit_of_mem (ha d)).eq, mul_assoc, mul_assoc]
    by_cases hx : CrossesRed (KLR.size ν + m) d z
    · rw [cycleProd_mul_e_eq_zero _ _ _ hx, mul_zero, mul_zero]
    have hlast : (cycleTriple (KLR.size ν + m) d z).1.getLast? ≠ some p := fun he =>
      hd' (Finset.mem_filter.2 ⟨hd, hx, he⟩)
    rw [cycleProd_mul_e, ← mul_assoc (π.unit P), h.unit_mul_e_eq_zero hlast, zero_mul, mul_zero]

variable (P) in
/-- The coefficients of a diagram. -/
def coeffsOf (z : Triple N L) :
    StendhalAlgebra P Λ N →ₗ[k] (ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) where
  toFun r := (h.exists_evalB_eq z r).choose
  map_add' r s := by
    have hr := (h.exists_evalB_eq (P := P) z r).choose_spec
    have hs := (h.exists_evalB_eq (P := P) z s).choose_spec
    have hrs := (h.exists_evalB_eq (P := P) z (r + s)).choose_spec
    exact sub_eq_zero.1 (h.evalB_eq_zero (sub_mem hrs.1 (add_mem hr.1 hs.1)) (by
      rw [map_sub, map_add, hrs.2, hr.2, hs.2, mul_add, add_mul, sub_self]))
  map_smul' c r := by
    have hr := (h.exists_evalB_eq (P := P) z r).choose_spec
    have hcr := (h.exists_evalB_eq (P := P) z (c • r)).choose_spec
    exact sub_eq_zero.1 (h.evalB_eq_zero (sub_mem hcr.1 (Submodule.smul_mem _ c hr.1)) (by
      rw [map_sub, map_smul, hcr.2, RingHom.id_apply, hr.2, mul_smul_comm, smul_mul_assoc,
        sub_self]))

lemma coeffsOf_eq {z : Triple N L} {r : StendhalAlgebra P Λ N}
    {F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)} (hF : F ∈ h.coeffs P z)
    (hr : h.evalB P z F = π.unit P * r * e P Λ z) : h.coeffsOf P z r = F := by
  have hs := (h.exists_evalB_eq (P := P) z r).choose_spec
  exact sub_eq_zero.1 (h.evalB_eq_zero (sub_mem hs.1 hF) (by
    rw [map_sub, show h.evalB P z (h.coeffsOf P z r) = _ from hs.2, hr, sub_self]))

variable (P) in
/-- The coefficients of a diagram, in the quotient. -/
def coord (z : Triple N L) :
    StendhalAlgebra P Λ N →ₗ[k] (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :=
  (Finsupp.mapRange.linearMap
    ((ofStendhal P lam ν).toLinearMap.compLeft (h.lengths z))).comp (h.coeffsOf P z)

/-- The coefficients of a diagram given by coefficients. -/
lemma coord_eq {z : Triple N L} {r : StendhalAlgebra P Λ N}
    {F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)} (hF : F ∈ h.coeffs P z)
    (hr : h.evalB P z F = π.unit P * r * e P Λ z) :
    h.coord P z r = F.mapRange (fun v d => ofStendhal P lam ν (v d))
      (funext fun _ => map_zero _) := by
  refine Finsupp.ext fun c => funext fun d => ?_
  simp [coord, h.coeffsOf_eq hF hr]

/-- The coefficients depend only on the part between the unit and the triple. -/
lemma coord_congr {z : Triple N L} {r s : StendhalAlgebra P Λ N}
    (hrs : π.unit P * r * e P Λ z = π.unit P * s * e P Λ z) : h.coord P z r = h.coord P z s := by
  obtain ⟨F, hF, hr⟩ := h.exists_evalB_eq (P := P) z r
  rw [h.coord_eq hF hr, h.coord_eq hF (hr.trans hrs)]

variable (P) in
/-- The families of coefficients in the quotient that are supported on the strands left over. -/
def quotientCoeffs (z : Triple N L) :
    Submodule k (h.lengths z → TensorProductAlgebra P lam ν) where
  carrier := {v | ∀ d, v d * TensorProductAlgebra.e P lam (h.inner z d) = v d}
  add_mem' := fun hv hw d => by simp [add_mul, hv d, hw d]
  zero_mem' := fun _ => by simp
  smul_mem' := fun a _ hv d => by simp [hv d]

lemma coord_mem (z : Triple N L) (r : StendhalAlgebra P Λ N) :
    (∀ c, h.coord P z r c ∈ h.quotientCoeffs P z) ∧
      (p = none → ∀ c, c ≠ 0 → h.coord P z r c = 0) := by
  obtain ⟨F, hF, hr⟩ := h.exists_evalB_eq (P := P) z r
  rw [h.coord_eq hF hr]
  refine ⟨fun c d => ?_, fun hp c hc => funext fun d => by simp [hF.2 hp c hc]⟩
  simp only [Finsupp.mapRange_apply, TensorProductAlgebra.e, ← map_mul, hF.1 c d]

variable (P) in
/-- Left multiplication of coefficients by an element of the smaller quotient. -/
def scale (z : Triple N L) (b : TensorProductAlgebra P lam ν) :
    (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
      ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν) :=
  Finsupp.mapRange.linearMap
    (LinearMap.pi fun d => (LinearMap.mulLeft k b).comp (LinearMap.proj d))

lemma coord_hom_mul (z : Triple N L) (b : StendhalAlgebra P lam ν) (r : StendhalAlgebra P Λ N) :
    h.coord P z (π.hom P b * r) = h.scale P z (ofStendhal P lam ν b) (h.coord P z r) := by
  obtain ⟨F, hF, hr⟩ := h.exists_evalB_eq (P := P) z r
  let G : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν) :=
    F.mapRange (fun v d => b * v d) (funext fun _ => mul_zero _)
  have hG : G ∈ h.coeffs P z :=
    ⟨fun c d => by simp [G, mul_assoc, hF.1 c d], fun hp c hc => funext fun d => by
      simp [G, hF.2 hp c hc]⟩
  have hev : h.evalB P z G = π.hom P b * h.evalB P z F := by
    clear hr hF hG
    simp only [G]
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F F' hF hF' =>
      rw [Finsupp.mapRange_add (fun _ _ => funext fun _ => mul_add _ _ _), map_add, map_add,
        mul_add, hF, hF']
    | single c v =>
      simp only [Finsupp.mapRange_single, evalB_single, map_mul, Finset.mul_sum, mul_assoc]
  have hb : π.unit P * π.hom P b = π.hom P b * π.unit P := by
    rw [← π.hom_one P, ← map_mul, ← map_mul, one_mul, mul_one]
  rw [h.coord_eq hF hr, h.coord_eq hG (by
    rw [hev, hr, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb])]
  refine Finsupp.ext fun c => funext fun d => ?_
  simp [scale, G]

lemma coord_x_mul (hp : p ≠ none) (z : Triple N L) (r : StendhalAlgebra P Λ N) :
    h.coord P z (x P Λ N (KLR.size ν + m) * r) = (h.coord P z r).mapDomain Nat.succ := by
  obtain ⟨F, hF, hr⟩ := h.exists_evalB_eq (P := P) z r
  have hG : F.mapDomain Nat.succ ∈ h.coeffs P z :=
    ⟨fun c d => by
      rcases c with _ | c
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
        simp
      · simp [Finsupp.mapDomain_apply Nat.succ_injective, hF.1 c d], fun h' => absurd h' hp⟩
  have hev : h.evalB P z (F.mapDomain Nat.succ) =
      x P Λ N (KLR.size ν + m) * h.evalB P z F := by
    clear hr hF hG
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F F' hF hF' => rw [Finsupp.mapDomain_add, map_add, map_add, mul_add, hF, hF']
    | single c v =>
      rw [Finsupp.mapDomain_single, h.evalB_single, h.evalB_single, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_assoc (x P Λ N _), (h.commute_x_hom (v d)).eq, pow_succ']
      simp only [mul_assoc]
  rw [h.coord_eq hF hr, h.coord_eq hG (by
    rw [hev, hr, ← mul_assoc, ← mul_assoc, ← mul_assoc, (h.commute_x_unit _).eq])]
  exact (Finsupp.mapDomain_mapRange _ _ _ _ fun _ _ => funext fun _ => map_add _ _ _).symm

lemma coord_x_pow_mul (hp : p ≠ none) (z : Triple N L) (r : StendhalAlgebra P Λ N) :
    ∀ c, h.coord P z (x P Λ N (KLR.size ν + m) ^ c * r) =
      (Finsupp.mapDomain Nat.succ)^[c] (h.coord P z r)
  | 0 => by simp
  | c + 1 => by
    rw [pow_succ', mul_assoc, h.coord_x_mul hp, coord_x_pow_mul hp z r c,
      Function.iterate_succ_apply']

lemma scale_iterate_mapDomain (z : Triple N L) (b : TensorProductAlgebra P lam ν)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ∀ c, h.scale P z b ((Finsupp.mapDomain Nat.succ)^[c] G) =
      (Finsupp.mapDomain Nat.succ)^[c] (h.scale P z b G)
  | 0 => rfl
  | c + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← scale_iterate_mapDomain z b G c]
    exact (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm

variable (P) in
/-- The diagram in `T^lam` of coefficients in the quotient. -/
def evalT (z : Triple N L) :
    (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k] TensorProductAlgebra P Λ N :=
  Finsupp.lsum k fun c => ∑ d : h.lengths z,
    (LinearMap.mulRight k (ofStendhal P Λ N
        (x P Λ N (KLR.size ν + m) ^ c * cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z))).comp
      ((π.quotientHom P h.isViolated_place :
        TensorProductAlgebra P lam ν →ₗ[k] TensorProductAlgebra P Λ N).comp (LinearMap.proj d))

lemma evalT_single (z : Triple N L) (c : ℕ) (v : h.lengths z → TensorProductAlgebra P lam ν) :
    h.evalT P z (Finsupp.single c v) = ∑ d : h.lengths z,
      π.quotientHom P h.isViolated_place (v d) * ofStendhal P Λ N
        (x P Λ N (KLR.size ν + m) ^ c * cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z) := by
  simp [evalT, mul_assoc]

/-- The diagram of the coefficients of `r` is `r`. -/
theorem evalT_coord (z : Triple N L) (r : StendhalAlgebra P Λ N) :
    h.evalT P z (h.coord P z r) = ofStendhal P Λ N (π.unit P * r * e P Λ z) := by
  obtain ⟨F, hF, hr⟩ := h.exists_evalB_eq (P := P) z r
  rw [h.coord_eq hF hr, ← hr]
  clear hr hF
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F F' hF hF' =>
    rw [Finsupp.mapRange_add (fun _ _ => funext fun _ => map_add _ _ _), map_add, map_add, map_add,
      hF, hF']
  | single c v =>
    rw [Finsupp.mapRange_single, h.evalT_single, h.evalB_single, map_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [π.quotientHom_ofStendhal P]
      simp only [map_mul, mul_assoc]

lemma evalT_scale (z : Triple N L) (b : TensorProductAlgebra P lam ν)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.evalT P z (h.scale P z b G) = π.quotientHom P h.isViolated_place b * h.evalT P z G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G G' hG hG' => simp only [map_add, mul_add, hG, hG']
  | single c v =>
    simp [scale, h.evalT_single, map_mul, Finset.mul_sum, mul_assoc]

lemma evalT_shift (z : Triple N L) (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.evalT P z (G.mapDomain Nat.succ) =
      ofStendhal P Λ N (x P Λ N (KLR.size ν + m)) * h.evalT P z G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G G' hG hG' => simp only [Finsupp.mapDomain_add, map_add, mul_add, hG, hG']
  | single c v =>
    rw [Finsupp.mapDomain_single, h.evalT_single, h.evalT_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨b, hb⟩ := TensorProductAlgebra.ofStendhal_surjective P lam (v d)
    rw [← hb, π.quotientHom_ofStendhal P, ← map_mul, ← map_mul, ← map_mul,
      ← mul_assoc (x P Λ N _) (π.hom P b), (h.commute_x_hom b).eq, pow_succ']
    simp only [mul_assoc]

/-- Every diagram of `T^lam` into triples ending in `p` has coefficients. -/
theorem exists_evalT_eq (z : Triple N L) (y : TensorProductAlgebra P Λ N)
    (hy : ofStendhal P Λ N (π.unit P) * y * TensorProductAlgebra.e P Λ z = y) :
    ∃ G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν),
      (∀ c, G c ∈ h.quotientCoeffs P z) ∧ (p = none → ∀ c, c ≠ 0 → G c = 0) ∧
        h.evalT P z G = y := by
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P Λ y
  exact ⟨h.coord P z r, (h.coord_mem z r).1, (h.coord_mem z r).2, by
    rw [h.evalT_coord, map_mul, map_mul]; exact hy⟩

/-- The diagram that takes a strand first to the far left and then to the end. -/
def relation (P : KLRParameters D k) (z : Triple N L) (d : h.lengths z) : StendhalAlgebra P Λ N :=
  cycleProd (tau P Λ N) (KLR.size ν + m) (KLR.size ν + m) *
    cycleProd (tauFromRight P Λ N (KLR.size ν + m)) (KLR.size ν + m) (KLR.size ν + m - d) *
      e P Λ z

variable (P) in
/-- The span of the relations among the coefficients. -/
def relations (z : Triple N L) :
    Submodule k (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :=
  Submodule.span k {G | p ≠ none ∧ ∃ (c : ℕ) (b : TensorProductAlgebra P lam ν) (d : h.lengths z),
    G = (Finsupp.mapDomain Nat.succ)^[c] (h.scale P z b (h.coord P z (h.relation P z d)))}

omit h in
/-- An element killed by the quotient map is a combination of violated diagrams. -/
lemma mem_span_violated {r : StendhalAlgebra P Λ N} (hr : ofStendhal P Λ N r = 0) :
    r ∈ Ideal.span {y : StendhalAlgebra P Λ N | ∃ u b, u.IsViolated ∧ y = e P Λ u * b} := by
  set J := Ideal.span {y : StendhalAlgebra P Λ N | ∃ u b, u.IsViolated ∧ y = e P Λ u * b}
  have : J.IsTwoSided := ⟨fun {a} b ha => by
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, b', hu, rfl⟩ := hy
      exact Ideal.subset_span ⟨u, b' * b, hu, mul_assoc _ _ _⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hy⟩
  have h' := TensorProductAlgebra.descend_ofStendhal (Ideal.Quotient.mkₐ k J)
    (fun u hu => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨u, 1, hu, (mul_one _).symm⟩))
    r
  rw [hr, map_zero] at h'
  exact Ideal.Quotient.eq_zero_iff_mem.1 h'.symm

omit h in
/-- A crossing above the first strand keeps a triple violated. -/
lemma isViolated_iff_head {u : Triple N L} :
    u.IsViolated ↔ ∃ i, u.1.head? = some (some i) := by
  constructor
  · rintro ⟨i, l, hl⟩
    exact ⟨i, by simp [hl]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hi
    exact ⟨i, l, hl⟩

omit h in
/-- A cycle word that is not full keeps a violated triple violated. -/
lemma isViolated_cycleTriple {n d : ℕ} (hn : KLR.size N + L = n + 1) (hd : d < n)
    {u : Triple N L} (hu : u.IsViolated) : (cycleTriple n d u).IsViolated := by
  obtain ⟨A, B, s, hz, hA, -, hc, -⟩ := exists_split_cycleTriple hn hd.le u
  rcases A with _ | ⟨a, A⟩
  · simp at hA
    omega
  obtain ⟨i, l, hl⟩ := hu
  rw [hz] at hl
  obtain rfl : a = some i := by simp at hl; exact hl.1
  exact ⟨i, A ++ B ++ [s], by rw [hc]; simp⟩

variable (P) in
/-- The diagrams that factor through a violated triple in which the last strand stays. -/
def innerViolated (_h : AddsLastStrand π p) : Submodule k (StendhalAlgebra P Λ N) :=
  Submodule.span k {y | 0 < KLR.size ν + m ∧ ∃ c u s, u.IsViolated ∧
    c ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m) ∧ y = c * e P Λ u * s}

lemma mul_mem_innerViolated {y : StendhalAlgebra P Λ N} (hy : y ∈ h.innerViolated P)
    {a : StendhalAlgebra P Λ N}
    (ha : a ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m))
    (s : StendhalAlgebra P Λ N) : a * y * s ∈ h.innerViolated P := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hn, c, u, t, hu, hc, rfl⟩ := hy
    exact Submodule.subset_span ⟨hn, a * c, u, t * s, hu, mul_mem ha hc, by simp only [mul_assoc]⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- The inner violated diagrams have no coefficients. -/
lemma coord_innerViolated (z : Triple N L) {y : StendhalAlgebra P Λ N}
    (hy : y ∈ h.innerViolated P) : h.coord P z y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hn, c, u, s, hu, hc, rfl⟩ := hy
    by_cases hlast : u.1.getLast? = some p
    swap
    · refine (h.coord_congr (s := 0) ?_).trans (map_zero _)
      rw [← mul_assoc, ← mul_assoc, ← (h.commute_unit_of_mem hc).eq, mul_assoc c,
        h.unit_mul_e_eq_zero hlast]
      simp
    obtain ⟨w, rfl⟩ := h.exists_extend hlast
    obtain ⟨f, hf, -⟩ := h.exists_attach_eq (mul_mem hc
      (IsCrossingFamily.le_strandSpan _ (e_mem_dotAlgebra (h.extend w))))
    rw [mul_assoc c, h.unit_eq, e_mul_sum_ite, if_pos (h.getLast?_extend w)] at hf
    have hw : w.IsViolated := by
      obtain ⟨i, l, hl⟩ := hu
      rw [h.extend_val] at hl
      rcases hw : w.1 with _ | ⟨a, l'⟩
      · have := w.length_eq
        rw [hw] at this
        simp at this
        omega
      · rw [hw] at hl
        simp only [List.cons_append, List.cons.injEq] at hl
        exact ⟨i, l', by rw [hw, hl.1]⟩
    rw [show c * e P Λ (h.extend w) * s = h.attach P f * e P Λ (h.extend w) * s by
        rw [hf, mul_assoc c _ (e P Λ (h.extend w)), StendhalAlgebra.e_mul_self],
      h.attach_mul_e_extend, h.attach_eq_sum _ subset_rfl, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, h.coord_hom_mul, Finsupp.mapRange_apply, map_mul,
      show ofStendhal P lam ν (e P lam w) = 0 from
        TensorProductAlgebra.e_eq_zero_of_isViolated P lam hw, mul_zero]
    exact Finsupp.ext fun c => funext fun d => by simp [scale]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

variable (P) in
/-- The idempotent of the violated triples. -/
def violatedUnit (_h : AddsLastStrand π p) : StendhalAlgebra P Λ N :=
  ∑ u : Triple N L, if u.IsViolated then e P Λ u else 0

/-- Past a full cycle word on a violated triple the other strands shift by one. -/
lemma exists_shift {g : StendhalAlgebra P Λ N} (hg : g ∈ strandSpan (dotAlgebra P Λ N)
    (tauFromRight P Λ N (KLR.size ν + m)) (KLR.size ν + m)) :
    Commute g (h.violatedUnit P) ∧
    ∃ g' ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m),
      cycleProd (tau P Λ N) (KLR.size ν + m) (KLR.size ν + m) * g * h.violatedUnit P -
        g' * cycleProd (tau P Λ N) (KLR.size ν + m) (KLR.size ν + m) * h.violatedUnit P ∈
          h.innerViolated P := by
  set n := KLR.size ν + m with hn
  set W := cycleProd (tau P Λ N) n n
  set F := h.violatedUnit P
  have hcomm : ∀ {g : StendhalAlgebra P Λ N},
      g ∈ strandSpan (dotAlgebra P Λ N) (tauFromRight P Λ N n) n → Commute g F := fun hg => by
    refine commute_strandSpan_sum (fun j hj => ⟨n - 1 - j, ?_, fun z hz => ?_⟩) hg
    · rw [tauFromRight, IsCrossingFamily.reverseFamily, if_pos (by omega)]
    · rwa [isViolated_iff_head, head?_swap (by omega), ← isViolated_iff_head]
  have hshort : ∀ {y}, y ∈ shorterSpan (dotAlgebra P Λ N) (tau P Λ N) n n →
      y * F ∈ h.innerViolated P := fun {y} hy => by
    refine Submodule.mul_induction_on (C := fun y => y * F ∈ h.innerViolated P) hy
      (fun b hb w hw => ?_) fun y z hy hz => by rw [add_mul]; exact add_mem hy hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, hl, rfl⟩ := hw
      rw [Set.mem_ofPred_eq] at hl
      rw [show F = ∑ u : Triple N L, if u.IsViolated then e P Λ u else 0 from rfl, Finset.mul_sum]
      refine sum_mem fun u _ => ?_
      split_ifs with hu
      · rw [mul_assoc, cycleProd_mul_e, ← mul_assoc]
        exact Submodule.subset_span ⟨by omega, b, _, _, isViolated_cycleTriple h.size_eq hl hu,
          hb, rfl⟩
      · simp
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy
  refine ⟨hcomm hg, ?_⟩
  induction hg using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · obtain ⟨y', hy', hmem⟩ :=
        IsCrossingFamily.cycleProd_mul_sub_mem (isCrossingFamily P Λ N) le_rfl hy
      exact ⟨y', IsCrossingFamily.le_strandSpan n hy', by rw [← sub_mul]; exact hshort hmem⟩
    · rw [Set.mem_ofPred_eq] at hj
      have hT : tauFromRight P Λ N n j = tau P Λ N (n - 2 - j + 1) := by
        rw [tauFromRight, IsCrossingFamily.reverseFamily, if_pos (by omega)]
        congr 1
        omega
      refine ⟨tau P Λ N (n - 2 - j), IsCrossingFamily.mem_strandSpan (by omega), ?_⟩
      rw [hT, ← sub_mul]
      exact hshort (IsCrossingFamily.cycleProd_mul_crossing_sub_mem (isCrossingFamily P Λ N)
        (a := n - 2 - j) (by omega))
  | algebraMap c =>
    exact ⟨algebraMap k _ c, Subalgebra.algebraMap_mem _ c, by
      rw [← Algebra.commutes, sub_self]
      exact zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨⟨a', ha', ea⟩, ⟨b', hb', eb⟩⟩ := And.intro ha hb
    refine ⟨a' + b', add_mem ha' hb', ?_⟩
    convert add_mem ea eb using 1
    simp only [mul_add, add_mul]
    abel
  | mul a b hga hgb ha hb =>
    obtain ⟨⟨a', ha', ea⟩, ⟨b', hb', eb⟩⟩ := And.intro ha hb
    refine ⟨a' * b', mul_mem ha' hb', ?_⟩
    have e1 := h.mul_mem_innerViolated ea (one_mem _) b
    have e2 := h.mul_mem_innerViolated eb ha' 1
    convert add_mem e1 e2 using 1
    simp only [one_mul, mul_one, sub_mul, mul_sub, mul_assoc]
    rw [← (hcomm hgb).eq]
    abel

/-- The relations hold in `T^lam`. -/
lemma evalT_relations {z : Triple N L} {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.relations P z) : h.evalT P z G = 0 := by
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨hp, c, b, d, rfl⟩ := hG
    induction c with
    | zero =>
      rw [Function.iterate_zero, id, h.evalT_scale, h.evalT_coord]
      obtain ⟨A, C, s, hz, hA, -, hc, -⟩ :=
        exists_split_cycleTriple h.size_eq (h.le_of_mem_lengths d) z
      have hs : s = p := by
        have := (Finset.mem_filter.1 d.2).2.2
        rw [hc, List.getLast?_append] at this
        simpa using this
      obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P Λ
        (n := KLR.size ν + m) (d := KLR.size ν + m - d) (Nat.sub_le _ _) z A C s hz (by omega)
      obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp
      have hv : ofStendhal P Λ N (e P Λ z') = 0 :=
        TensorProductAlgebra.e_eq_zero_of_isViolated P Λ ⟨i, A ++ C, by rw [hz', hs]; rfl⟩
      rw [relation, mul_assoc (cycleProd _ _ _), he]
      simp [hv]
    | succ c ih => rw [Function.iterate_succ_apply', h.evalT_shift, ih, mul_zero]
  | zero => simp
  | add G G' _ _ hG hG' => rw [map_add, hG, hG', add_zero]
  | smul c G _ hG => rw [map_smul, hG, smul_zero]

/-- The coefficients of a violated diagram lie in the span of the relations. -/
lemma coord_mem_relations (z : Triple N L) {r : StendhalAlgebra P Λ N}
    (hr : ofStendhal P Λ N r = 0) : h.coord P z r ∈ h.relations P z := by
  set n := KLR.size ν + m with hn
  set W := cycleProd (tau P Λ N) n n
  set F := h.violatedUnit P
  have hfull : ∀ (c : StendhalAlgebra P Λ N),
      c ∈ strandSpan (dotAlgebra P Λ N) (tau P Λ N) n → ∀ d ≤ n,
      h.coord P z (c * W * F * cycleProd (tauFromRight P Λ N n) n d) ∈ h.relations P z := by
    intro c hc d hd
    obtain ⟨A, C, s, hz, hA⟩ := z.exists_split₁ (a := d) (by have := h.size_eq; omega)
    obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P Λ hd z A C s hz hA
    have hFz : F * e P Λ z' = if z'.IsViolated then e P Λ z' else 0 := sum_ite_mul_e _ _
    have htop : (cycleTriple n n z').1 = A ++ C ++ [s] := by
      have := z'.length_eq
      rw [hz'] at this
      simp at this
      have hs := h.size_eq
      simpa using cycleTriple_split n z' [] (A ++ C) [] s (by simpa using hz') (by simp; omega)
        (by simp)
    by_cases hgood : s = p ∧ p ≠ none
    swap
    · refine Eq.subst (h.coord_congr (s := 0) ?_).symm (by simp)
      simp only [mul_assoc, he, mul_zero, zero_mul]
      rw [← mul_assoc F, hFz]
      by_cases hv : z'.IsViolated
      · rw [if_pos hv, ← mul_assoc W, cycleProd_mul_e, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← (h.commute_unit_of_mem hc).eq, mul_assoc c, h.unit_mul_e_eq_zero, mul_zero, zero_mul,
          zero_mul]
        rw [htop, List.getLast?_append]
        simp only [List.getLast?_singleton, Option.some_or]
        intro hs
        obtain ⟨i, l, hl⟩ := hv
        rw [hz'] at hl
        obtain rfl : s = some i := by simpa using (List.cons.inj hl).1
        exact hgood ⟨Option.some.inj hs, by rw [← Option.some.inj hs]; simp⟩
      · simp [hv]
    obtain ⟨rfl, hp⟩ := hgood
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hp
    have hd' : n - d ∈ h.lengths z := by
      obtain ⟨A', B', s', hz2, hA', hB', hc', hx⟩ :=
        exists_split_cycleTriple h.size_eq (Nat.sub_le n d) z
      have hAA : A = A' ∧ some i :: C = s' :: B' :=
        List.append_inj (hz.symm.trans hz2) (by omega)
      obtain ⟨rfl, hCC⟩ := hAA
      simp only [List.cons.injEq] at hCC
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun hcr => ?_, ?_⟩
      · simp [← hCC.1] at hx
        exact hx hcr
      · rw [hc', List.getLast?_append, ← hCC.1]
        rfl
    have hM : h.coord P z (c * W * F * cycleProd (tauFromRight P Λ N n) n d) =
        h.coord P z (c * π.unit P * h.relation P z ⟨n - d, hd'⟩) := by
      have hv : z'.IsViolated := ⟨i, A ++ C, by rw [hz']; rfl⟩
      refine h.coord_congr ?_
      rw [relation, show n - (n - d) = d by omega]
      simp only [mul_assoc, StendhalAlgebra.e_mul_self, he, ← mul_assoc F, hFz, if_pos hv]
      rw [← mul_assoc (π.unit P) c, ← mul_assoc (π.unit P) c, ← (h.commute_unit_of_mem hc).eq,
        mul_assoc c, mul_assoc c, ← mul_assoc (π.unit P) (π.unit P), π.unit_mul_unit, ← hn, he]
    rw [hM]
    obtain ⟨f, hf, -⟩ := h.exists_attach_eq hc
    rw [← hf, h.attach_eq_sum _ subset_rfl, Finset.sum_mul, map_sum]
    refine sum_mem fun j _ => ?_
    rw [mul_assoc, h.coord_hom_mul]
    refine Submodule.subset_span ⟨hp, j, ofStendhal P lam ν (f j), ⟨n - d, hd'⟩, ?_⟩
    rw [h.coord_x_pow_mul hp, h.scale_iterate_mapDomain]
  have hviol : ∀ (u : Triple N L) (a b : StendhalAlgebra P Λ N), u.IsViolated →
      h.coord P z (a * (e P Λ u * b)) ∈ h.relations P z := by
    intro u a b hu
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_lastCycle h.size_eq a
    obtain ⟨g, hg, rfl⟩ := exists_eq_sum_firstCycle h.size_eq b
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine sum_mem fun d' hd' => sum_mem fun d hd => ?_
    have hdn : d ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
    rcases lt_or_eq_of_le hdn with hlt | rfl
    · rw [h.coord_innerViolated z (y := _) ?_]
      · exact zero_mem _
      rw [mul_assoc (c d), ← mul_assoc (cycleProd _ _ d), cycleProd_mul_e]
      simp only [← mul_assoc]
      refine Submodule.subset_span ⟨by omega, c d, cycleTriple n d u, cycleProd (tau P Λ N) n d *
        (g d' * cycleProd (tauFromRight P Λ N n) n d'), isViolated_cycleTriple h.size_eq hlt hu,
        hc d, by simp only [mul_assoc]; rfl⟩
    have hueg : e P Λ u * g d' ∈ strandSpan (dotAlgebra P Λ N) (tauFromRight P Λ N n) n :=
      mul_mem (IsCrossingFamily.le_strandSpan _ (e_mem_dotAlgebra u)) (hg d')
    obtain ⟨hFc, g', hg', hmem⟩ := h.exists_shift hueg
    have heu : e P Λ u * g d' = e P Λ u * g d' * F := by
      rw [hFc.eq, ← mul_assoc]
      exact congrArg (· * g d') ((sum_ite_mul_e _ _).trans (if_pos hu)).symm
    have e1 : c n * cycleProd (tau P Λ N) n n * (e P Λ u * (g d' *
        cycleProd (tauFromRight P Λ N n) n d')) =
        c n * (W * (e P Λ u * g d') * F - g' * W * F) * cycleProd (tauFromRight P Λ N n) n d' +
          c n * g' * W * F * cycleProd (tauFromRight P Λ N n) n d' := by
      rw [← mul_assoc (e P Λ u), heu]
      simp only [mul_sub, sub_mul, mul_assoc]
      rw [← mul_assoc F F, show F * F = F from by
        refine (Finset.mul_sum _ _ _).trans ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hv
        · exact (sum_ite_mul_e _ _).trans (if_pos hv)
        · simp]
      abel
    rw [e1, map_add, h.coord_innerViolated z (h.mul_mem_innerViolated hmem (hc n) _), zero_add]
    exact hfull _ (mul_mem (hc n) hg') d' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd'))
  suffices key : ∀ a, h.coord P z (a * r) ∈ h.relations P z by simpa using key 1
  have hJ := mem_span_violated hr
  clear hr
  induction hJ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, b, hu, rfl⟩ := hy
    exact fun a => hviol u a b hu
  | zero => simp
  | add y y' _ _ hy hy' => intro a; rw [mul_add, map_add]; exact add_mem (hy a) (hy' a)
  | smul c y _ hy => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hy _

/-- The coefficients of zero are the combinations of the relations. -/
theorem evalT_eq_zero_iff {z : Triple N L}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : ∀ c, G c ∈ h.quotientCoeffs P z) (hred : p = none → ∀ c, c ≠ 0 → G c = 0) :
    h.evalT P z G = 0 ↔ G ∈ h.relations P z := by
  refine ⟨fun h0 => ?_, h.evalT_relations⟩
  have hlift : ∀ c d, ∃ r, ofStendhal P lam ν r = G c d ∧ (G c d = 0 → r = 0) := fun c d => by
    by_cases h' : G c d = 0
    · exact ⟨0, by simp [h'], fun _ => rfl⟩
    · obtain ⟨r, hr⟩ := TensorProductAlgebra.ofStendhal_surjective P lam (G c d)
      exact ⟨r, hr, fun e => absurd e h'⟩
  choose r hr hr0 using hlift
  let F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν) :=
    Finsupp.onFinset G.support (fun c d => r c d * e P lam (h.inner z d)) fun c hc => by
      refine Finsupp.mem_support_iff.2 fun e => hc (funext fun d => ?_)
      rw [hr0 c d (by rw [e]; rfl), zero_mul]
      rfl
  have hF : F ∈ h.coeffs P z := ⟨fun c d => by simp [F, mul_assoc, StendhalAlgebra.e_mul_self],
    fun hp c hc => funext fun d => by simp [F, hr0 c d (by rw [hred hp c hc]; rfl)]⟩
  have hcoord : h.coord P z (h.evalB P z F) = G := by
    rw [h.coord_eq hF (r := h.evalB P z F)]
    · exact Finsupp.ext fun c => funext fun d => by
        simpa [F, map_mul, hr, TensorProductAlgebra.e] using hG c d
    · rw [h.evalB_eq_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [mul_assoc, StendhalAlgebra.e_mul_self]
      rw [← mul_assoc (π.unit P), h.attach_eq_sum _ subset_rfl, Finset.mul_sum]
      refine congrArg (· * _) (Finset.sum_congr rfl fun c _ => ?_)
      rw [← mul_assoc, ← π.hom_one P, ← map_mul, one_mul]
  rw [← hcoord]
  refine h.coord_mem_relations z ?_
  have e2 := h.evalT_coord (P := P) z (h.evalB P z F)
  rw [hcoord, h0] at e2
  rw [e2, h.evalB_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
  simp only [mul_assoc, StendhalAlgebra.e_mul_self]
  rw [← mul_assoc (π.unit P), h.attach_eq_sum _ subset_rfl, Finset.mul_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← mul_assoc, ← π.hom_one P, ← map_mul, one_mul]

end AddsLastStrand

end Canon.Stendhal

end
