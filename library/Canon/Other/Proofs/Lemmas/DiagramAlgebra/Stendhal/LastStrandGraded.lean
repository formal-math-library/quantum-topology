import Canon.Other.Proofs.Lemmas.Algebra.GradedProjection
import Canon.Other.Proofs.Lemmas.Algebra.PolynomialEndomorphism
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedCorner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandExact

/-!
# The graded presentation by the last strand

When the cycle words and relations of `LastStrandExact` have given degrees, the coefficients of
homogeneous diagrams are homogeneous. For a black last strand the relations are the image of an
injective map of coefficients, so in each degree there is a short exact sequence.

## Main statements

* `Canon.Stendhal.AddsLastStrand.exists_mem_gradedCoeffs_evalT_eq`: exactness at the diagrams.
* `Canon.Stendhal.AddsLastStrand.exists_relationMap_eq`: exactness at the coefficients.
* `Canon.Stendhal.AddsLastStrand.relationMap_eq_zero`: injectivity.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (cycleProd)
open TensorProductAlgebra (ofStendhal corner)

variable {I : Type u}

namespace AddsLastStrand

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)
  {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}

include h

/-- Degrees of the last dot, the cycle words and the relations. -/
structure Degrees (P : KLRParameters D k) (z : Triple N L) where
  /-- The degree of the last dot. -/
  dot : ℤ
  /-- The degrees of the cycle words. -/
  cycle : h.lengths z → ℤ
  /-- The degrees of the relations. -/
  rel : h.lengths z → ℤ
  x_mem : ∀ w, x P Λ N (KLR.size ν + m) * e P Λ (h.extend w) ∈
    StendhalAlgebra.degreePiece P Λ N dot
  cycle_mem : ∀ d : h.lengths z, cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z ∈
    StendhalAlgebra.degreePiece P Λ N (cycle d)
  rel_mem : p ≠ none → ∀ d, h.relation P z d ∈ StendhalAlgebra.degreePiece P Λ N (rel d)

variable {z : Triple N L} (g : h.Degrees P z)

omit h in
lemma hom_e_mem (w : Triple ν m) :
    π.hom P (e P lam w) ∈ StendhalAlgebra.degreePiece P Λ N 0 :=
  π.hom_mem_degreePiece P (Submodule.subset_span (HasDegree.e w))

/-- A term of a family of coefficients has a degree. -/
lemma pow_mul_cycle_mem (c : ℕ) (d : h.lengths z) :
    x P Λ N (KLR.size ν + m) ^ c * cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z ∈
      StendhalAlgebra.degreePiece P Λ N (c * g.dot + g.cycle d) := by
  induction c with
  | zero => simpa using g.cycle_mem d
  | succ c ih =>
    have h1 := SetLike.GradedMul.mul_mem (g.x_mem (h.inner z d)) ih
    rw [show (g.dot + (c * g.dot + g.cycle d) : ℤ) = (c + 1 : ℕ) * g.dot + g.cycle d by
      push_cast; ring] at h1
    convert h1 using 1
    have hx : Commute (e P Λ (h.extend (h.inner z d))) (x P Λ N (KLR.size ν + m) ^ c) :=
      Commute.pow_right (show Commute (e P Λ (h.extend (h.inner z d))) (x P Λ N (KLR.size ν + m))
        from (StendhalAlgebra.x_mul_e P Λ _ _).symm) c
    rw [pow_succ', mul_assoc (x P Λ N _ ^ c), cycleProd_mul_e, ← h.extend_inner z d]
    simp only [mul_assoc]
    rw [← mul_assoc (e P Λ _) (x P Λ N _ ^ c), hx.eq, mul_assoc (x P Λ N _ ^ c),
      cycleProd_mul_e, ← h.extend_inner z d, ← mul_assoc (e P Λ _) (e P Λ _),
      StendhalAlgebra.e_mul_self]

/-- The homogeneous part of a family of coefficients. -/
def projCoeffs (r : h.lengths z → ℤ) (δ : ℤ) :
    (ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) →ₗ[k]
      ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν) :=
  Finsupp.lsum k fun c => (Finsupp.lsingle c).comp (LinearMap.pi fun d =>
    (GradedAlgebra.proj (StendhalAlgebra.degreePiece P lam ν) (δ - c * g.dot - r d)).comp
      (LinearMap.proj d))

lemma projCoeffs_apply (r : h.lengths z → ℤ) (δ : ℤ)
    (F : ℕ →₀ (h.lengths z → StendhalAlgebra P lam ν)) (c : ℕ) (d : h.lengths z) :
    h.projCoeffs g r δ F c d =
      GradedAlgebra.proj (StendhalAlgebra.degreePiece P lam ν) (δ - c * g.dot - r d) (F c d) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [map_add, hF, hG]
  | single c' v =>
    rcases eq_or_ne c' c with rfl | hne
    · simp [projCoeffs]
    · simp [projCoeffs, hne]

/-- The coefficients of a homogeneous diagram are homogeneous. -/
theorem coord_mem_degreePiece {δ : ℤ} {r : StendhalAlgebra P Λ N}
    (hr : r ∈ StendhalAlgebra.degreePiece P Λ N δ) (c : ℕ) (d : h.lengths z) :
    h.coord P z r c d ∈ TensorProductAlgebra.degreePiece P lam ν (δ - c * g.dot - g.cycle d) := by
  obtain ⟨F, hF, hFr⟩ := h.exists_evalB_eq (P := P) z r
  have hy : π.unit P * r * e P Λ z ∈ StendhalAlgebra.degreePiece P Λ N δ := by
    have h1 : π.unit P ∈ StendhalAlgebra.degreePiece P Λ N 0 := by
      rw [← π.hom_one P, ← StendhalAlgebra.sum_e P lam, map_sum]
      exact sum_mem fun w _ => hom_e_mem w
    simpa using SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h1 hr)
      (Submodule.subset_span (R := k) (HasDegree.e (P := P) (lam := Λ) z) :
        e P Λ z ∈ StendhalAlgebra.degreePiece P Λ N 0)
  have hev : h.evalB P z (h.projCoeffs g g.cycle δ F) =
      GradedAlgebra.proj (StendhalAlgebra.degreePiece P Λ N) δ (h.evalB P z F) := by
    clear hF hFr
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F G hF hG => simp only [map_add, hF, hG]
    | single c v =>
      rw [projCoeffs, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
        h.evalB_single, h.evalB_single, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [GradedAlgebra.proj_mul_of_right_mem _ (h.pow_mul_cycle_mem g c d),
        show GradedAlgebra.proj (StendhalAlgebra.degreePiece P Λ N) (δ - (c * g.dot + g.cycle d))
            (π.hom P (v d)) = π.hom P (GradedAlgebra.proj (StendhalAlgebra.degreePiece P lam ν)
              (δ - (c * g.dot + g.cycle d)) (v d)) from
          GradedAlgebra.proj_map (StendhalAlgebra.degreePiece P lam ν)
            (StendhalAlgebra.degreePiece P Λ N) (π.hom P : StendhalAlgebra P lam ν →ₗ[k] _)
            (fun _ _ ha => π.hom_mem_degreePiece P ha) _ _,
        sub_add_eq_sub_sub]
      rfl
  have hmem : h.projCoeffs g g.cycle δ F ∈ h.coeffs P z := by
    refine ⟨fun c d => ?_, fun hp c hc => funext fun d => ?_⟩
    · rw [h.projCoeffs_apply]
      conv_rhs => rw [← hF.1 c d]
      rw [GradedAlgebra.proj_mul_of_right_mem _
        (show e P lam (h.inner z d) ∈ StendhalAlgebra.degreePiece P lam ν 0 from
          Submodule.subset_span (HasDegree.e _)), sub_zero]
    · simp [h.projCoeffs_apply, hF.2 hp c hc]
  rw [h.coord_eq hmem (by rw [hev, hFr, GradedAlgebra.proj_of_mem _ hy])]
  rw [Finsupp.mapRange_apply, h.projCoeffs_apply]
  exact ⟨_, GradedAlgebra.proj_mem _ _ _, rfl⟩

variable (P z) in
/-- Multiplication of fixed coefficients from the left, as a linear map. -/
def scaleBy (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    TensorProductAlgebra P lam ν →ₗ[k] ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν) where
  toFun b := h.scale P z b G
  map_add' a b := Finsupp.ext fun c => funext fun d => by simp [scale, add_mul]
  map_smul' a b := Finsupp.ext fun c => funext fun d => by simp [scale]

variable (P z) in
/-- The relations with coefficients on their left. -/
def relationMap :
    (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
      ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν) :=
  Finsupp.lsum k fun c => ∑ d : h.lengths z,
    ((Finsupp.lmapDomain (h.lengths z → TensorProductAlgebra P lam ν) k Nat.succ) ^ c).comp
      ((h.scaleBy P z (h.coord P z (h.relation P z d))).comp (LinearMap.proj d))

lemma relationMap_single (c : ℕ) (v : h.lengths z → TensorProductAlgebra P lam ν) :
    h.relationMap P z (Finsupp.single c v) = ∑ d : h.lengths z,
      (Finsupp.mapDomain Nat.succ)^[c] (h.scale P z (v d) (h.coord P z (h.relation P z d))) := by
  rw [relationMap, Finsupp.lsum_single, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.comp_apply, Module.End.pow_apply]
  rfl

lemma relationMap_shift (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.relationMap P z (G.mapDomain Nat.succ) = (h.relationMap P z G).mapDomain Nat.succ := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G H hG hH => simp only [Finsupp.mapDomain_add, map_add, hG, hH]
  | single c v =>
    rw [Finsupp.mapDomain_single, h.relationMap_single, h.relationMap_single,
      Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun d _ => by rw [Function.iterate_succ_apply']

lemma apply_iterate_mapDomain (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ∀ c i : ℕ, (Finsupp.mapDomain Nat.succ)^[c] G i = if c ≤ i then G (i - c) else 0
  | 0, i => by simp
  | c + 1, 0 => by
    rw [Function.iterate_succ_apply', Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp
  | c + 1, i + 1 => by
    rw [Function.iterate_succ_apply', Finsupp.mapDomain_apply Nat.succ_injective,
      apply_iterate_mapDomain G c i]
    simp

variable (P z) in
/-- Restriction of coefficients to the strands left over. -/
def restrict :
    (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
      ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν) :=
  Finsupp.mapRange.linearMap (LinearMap.pi fun d =>
    (LinearMap.mulRight k (TensorProductAlgebra.e P lam (h.inner z d))).comp (LinearMap.proj d))

lemma restrict_mem (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) (c : ℕ) :
    h.restrict P z G c ∈ h.quotientCoeffs P z := fun d => by
  simp [restrict, mul_assoc, TensorProductAlgebra.e_mul_self]

lemma restrict_eq_self {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : ∀ c, G c ∈ h.quotientCoeffs P z) : h.restrict P z G = G :=
  Finsupp.ext fun c => funext fun d => by simpa [restrict] using hG c d

lemma restrict_shift (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.restrict P z (G.mapDomain Nat.succ) = (h.restrict P z G).mapDomain Nat.succ :=
  (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm

/-- A relation passes through the triple left over. -/
lemma extend_mul_relation (d : h.lengths z) :
    e P Λ (h.extend (h.inner z d)) * h.relation P z d = h.relation P z d := by
  obtain ⟨A, B, s, hz, hA, hB, hc, -⟩ :=
    exists_split_cycleTriple h.size_eq (h.le_of_mem_lengths d) z
  obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P Λ (n := KLR.size ν + m)
    (d := KLR.size ν + m - d) (Nat.sub_le _ _) z A B s hz (by omega)
  have ht : cycleTriple (KLR.size ν + m) (KLR.size ν + m) z' = h.extend (h.inner z d) := by
    refine Triple.ext ?_
    rw [h.extend_inner, hc, cycleTriple_split (KLR.size ν + m) z' [] (A ++ B) [] s
      (by simpa using hz') (by simp; omega) (by simp)]
    simp
  rw [relation, mul_assoc (cycleProd _ _ _), he, ← mul_assoc (cycleProd _ _ _) (e P Λ z'),
    cycleProd_mul_e, ht]
  simp only [← mul_assoc, StendhalAlgebra.e_mul_self]

lemma scale_inner_coord_relation (b : TensorProductAlgebra P lam ν) (d : h.lengths z) :
    h.scale P z (b * TensorProductAlgebra.e P lam (h.inner z d))
        (h.coord P z (h.relation P z d)) =
      h.scale P z b (h.coord P z (h.relation P z d)) := by
  conv_rhs => rw [← h.extend_mul_relation d, ← h.hom_e, h.coord_hom_mul]
  exact Finsupp.ext fun c => funext fun d' => by
    simp [scale, TensorProductAlgebra.e]

/-- The relations only depend on the restricted coefficients. -/
lemma relationMap_restrict (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.relationMap P z (h.restrict P z G) = h.relationMap P z G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G H hG hH => simp only [map_add, hG, hH]
  | single c v =>
    simp only [restrict, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      h.relationMap_single, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.mulRight_apply, h.scale_inner_coord_relation]

lemma relations_eq_range (hp : p ≠ none) :
    h.relations P z = LinearMap.range (h.relationMap P z) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨-, c, b, d, rfl⟩
    refine ⟨Finsupp.single c (Pi.single d b), ?_⟩
    rw [h.relationMap_single, Finset.sum_eq_single d]
    · simp
    · intro d' _ hne
      rw [Pi.single_eq_of_ne hne, show h.scale P z (0 : TensorProductAlgebra P lam ν) _ = 0 from
        map_zero (h.scaleBy P z _)]
      exact Function.iterate_fixed Finsupp.mapDomain_zero c
    · simp
  · rintro _ ⟨G, rfl⟩
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G H hG hH => rw [map_add]; exact add_mem hG hH
    | single c v =>
      rw [h.relationMap_single]
      exact sum_mem fun d _ => Submodule.subset_span ⟨hp, c, v d, d, rfl⟩

lemma relations_eq_bot (hp : p = none) : h.relations P z = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨hne, -⟩
  exact absurd hp hne

/-- The relations are independent. -/
theorem relationMap_eq_zero (hp : p ≠ none)
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : ∀ c, G c ∈ h.quotientCoeffs P z) (h0 : h.relationMap P z G = 0) : G = 0 := by
  let Φ := h.relationMap P z + (LinearMap.id - h.restrict P z)
  have hΦ : Function.Injective Φ := by
    refine injective_of_commute_shift Φ (fun f => ?_) ?_
    · simp only [Φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        h.relationMap_shift, h.restrict_shift]
      rw [show Finsupp.mapDomain Nat.succ (h.relationMap P z f + (f - h.restrict P z f)) =
        Finsupp.lmapDomain _ k Nat.succ (h.relationMap P z f + (f - h.restrict P z f)) from rfl,
        map_add, map_sub]
      rfl
    · let E := (h.evalT P z).comp (h.restrict P z)
      have hle : LinearMap.ker E ≤ LinearMap.range Φ := fun f hf => by
        have h1 := (h.evalT_eq_zero_iff (h.restrict_mem f) fun h' => absurd h' hp).1 hf
        rw [h.relations_eq_range hp] at h1
        obtain ⟨H, hH⟩ := h1
        refine ⟨h.restrict P z H + (f - h.restrict P z f), ?_⟩
        simp only [Φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add,
          map_sub, h.relationMap_restrict, hH, h.restrict_eq_self (h.restrict_mem f),
          h.restrict_eq_self (h.restrict_mem H)]
        abel
      have : FiniteDimensional k
          ((ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) ⧸ LinearMap.ker E) :=
        LinearEquiv.finiteDimensional E.quotKerEquivRange.symm
      exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  refine hΦ ?_
  simp [Φ, h0, h.restrict_eq_self hG]

/-- The homogeneous coefficients with `w` on top. -/
def gradedCoeffs (r : h.lengths z → ℤ) (w : Triple ν m) (δ : ℤ) :
    Submodule k (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) where
  carrier := {G | (∀ (c : ℕ) d, G c d ∈ corner P lam w (h.inner z d) (δ - c * g.dot - r d)) ∧
    (p = none → ∀ c, c ≠ 0 → G c = 0)}
  add_mem' := fun ha hb => ⟨fun c d => add_mem (ha.1 c d) (hb.1 c d),
    fun hp c hc => by simp [ha.2 hp c hc, hb.2 hp c hc]⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl⟩
  smul_mem' := fun a _ ha => ⟨fun c d => Submodule.smul_mem _ a (ha.1 c d),
    fun hp c hc => by simp [ha.2 hp c hc]⟩

lemma mem_quotientCoeffs_of_mem {r : h.lengths z → ℤ} {w : Triple ν m} {δ : ℤ}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g r w δ) (c : ℕ) : G c ∈ h.quotientCoeffs P z :=
  fun d => (hG.1 c d).2.2

/-- The diagram of homogeneous coefficients is homogeneous. -/
theorem evalT_mem_corner {w : Triple ν m} {δ : ℤ}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g g.cycle w δ) :
    h.evalT P z G ∈ corner P Λ (h.extend w) z δ := by
  rw [show h.evalT P z G = G.sum fun c v => h.evalT P z (Finsupp.single c v) by
    rw [← map_finsuppSum, G.sum_single]]
  refine sum_mem fun c _ => ?_
  simp only [h.evalT_single]
  refine sum_mem fun d _ => ?_
  obtain ⟨h1, h2, -⟩ := hG.1 c d
  have hy := π.quotientHom_mem_degreePiece P (hπ := h.isViolated_place) h1
  have hw : TensorProductAlgebra.e P Λ (h.extend w) * π.quotientHom P h.isViolated_place (G c d) =
      π.quotientHom P h.isViolated_place (G c d) := by
    conv_rhs => rw [← h2, map_mul]
    rw [TensorProductAlgebra.e, TensorProductAlgebra.e, π.quotientHom_ofStendhal P, h.hom_e]
  refine ⟨?_, by rw [← mul_assoc, hw], ?_⟩
  · have := SetLike.GradedMul.mul_mem hy (show ofStendhal P Λ N (x P Λ N (KLR.size ν + m) ^ c *
      cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z) ∈
        TensorProductAlgebra.degreePiece P Λ N (c * g.dot + g.cycle d) from
      ⟨_, h.pow_mul_cycle_mem g c d, rfl⟩)
    rwa [show δ - c * g.dot - g.cycle d + (c * g.dot + g.cycle d) = δ by ring] at this
  · rw [mul_assoc, TensorProductAlgebra.e, ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self]

/-- Every homogeneous diagram has homogeneous coefficients. -/
theorem exists_mem_gradedCoeffs_evalT_eq {w : Triple ν m} {δ : ℤ}
    {y : TensorProductAlgebra P Λ N} (hy : y ∈ corner P Λ (h.extend w) z δ) :
    ∃ G ∈ h.gradedCoeffs g g.cycle w δ, h.evalT P z G = y := by
  obtain ⟨⟨r, hr, rfl⟩, hl, hr'⟩ := hy
  let r' := π.hom P (e P lam w) * r
  have hr'mem : r' ∈ StendhalAlgebra.degreePiece P Λ N δ := by
    have := SetLike.GradedMul.mul_mem (hom_e_mem (P := P) (π := π) w) hr
    rwa [zero_add] at this
  refine ⟨h.coord P z r', ⟨fun c d => ⟨h.coord_mem_degreePiece g hr'mem c d, ?_,
    (h.coord_mem z r').1 c d⟩, (h.coord_mem z r').2⟩, ?_⟩
  · rw [show r' = π.hom P (e P lam w) * r from rfl, h.coord_hom_mul]
    simp [scale, ← mul_assoc, ← map_mul, StendhalAlgebra.e_mul_self, TensorProductAlgebra.e]
  · rw [h.evalT_coord, show r' = π.hom P (e P lam w) * r from rfl, h.hom_e, ← mul_assoc,
      h.unit_mul_e_extend, map_mul, map_mul]
    show TensorProductAlgebra.e P Λ (h.extend w) * _ * _ = _
    rw [show TensorProductAlgebra.e P Λ (h.extend w) * ofStendhal P Λ N r = ofStendhal P Λ N r
      from hl]
    exact hr'

/-- The homogeneous part of a family of coefficients in the quotient. -/
def projQuotientCoeffs (r : h.lengths z → ℤ) (δ : ℤ) :
    (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
      ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν) :=
  Finsupp.lsum k fun c => (Finsupp.lsingle c).comp (LinearMap.pi fun d =>
    (GradedAlgebra.proj (TensorProductAlgebra.degreePiece P lam ν) (δ - c * g.dot - r d)).comp
      (LinearMap.proj d))

lemma projQuotientCoeffs_apply (r : h.lengths z → ℤ) (δ : ℤ)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) (c : ℕ) (d : h.lengths z) :
    h.projQuotientCoeffs g r δ G c d = GradedAlgebra.proj
      (TensorProductAlgebra.degreePiece P lam ν) (δ - c * g.dot - r d) (G c d) := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp [map_add, hF, hG]
  | single c' v =>
    rcases eq_or_ne c' c with rfl | hne
    · simp [projQuotientCoeffs]
    · simp [projQuotientCoeffs, hne]

/-- The relations preserve degrees. -/
lemma projQuotientCoeffs_relationMap (hp : p ≠ none) (δ : ℤ)
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    h.projQuotientCoeffs g g.cycle δ (h.relationMap P z G) =
      h.relationMap P z (h.projQuotientCoeffs g g.rel δ G) := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, hF, hG]
  | single c v =>
    rw [show h.projQuotientCoeffs g g.rel δ (Finsupp.single c v) = Finsupp.single c fun d =>
      GradedAlgebra.proj (TensorProductAlgebra.degreePiece P lam ν)
        (δ - c * g.dot - g.rel d) (v d) by
      rw [projQuotientCoeffs, Finsupp.lsum_single]; rfl]
    rw [h.relationMap_single, h.relationMap_single, map_sum]
    refine Finset.sum_congr rfl fun d _ => Finsupp.ext fun i => funext fun d' => ?_
    rw [h.projQuotientCoeffs_apply, h.apply_iterate_mapDomain, h.apply_iterate_mapDomain]
    split_ifs with hi
    · simp only [scale, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
        LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply]
      rw [GradedAlgebra.proj_mul_of_right_mem _
        (h.coord_mem_degreePiece g (g.rel_mem hp d) (i - c) d')]
      congr 2
      push_cast [Nat.cast_sub hi]
      ring_nf
    · simp

/-- Homogeneous coefficients that give zero come from homogeneous coefficients of relations. -/
theorem exists_relationMap_eq (hp : p ≠ none) {w : Triple ν m} {δ : ℤ}
    {G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hG : G ∈ h.gradedCoeffs g g.cycle w δ) (h0 : h.evalT P z G = 0) :
    ∃ H ∈ h.gradedCoeffs g g.rel w δ, h.relationMap P z H = G := by
  have h1 := (h.evalT_eq_zero_iff (h.mem_quotientCoeffs_of_mem g hG)
    fun h' => absurd h' hp).1 h0
  rw [h.relations_eq_range hp] at h1
  obtain ⟨H, rfl⟩ := h1
  let ew := TensorProductAlgebra.e P lam w
  let H' := h.restrict P z (h.scale P z ew (h.projQuotientCoeffs g g.rel δ H))
  refine ⟨H', ⟨fun c d => ⟨?_, ?_, h.restrict_mem _ c d⟩, fun h' => absurd h' hp⟩, ?_⟩
  · have hmem : ew * GradedAlgebra.proj (TensorProductAlgebra.degreePiece P lam ν)
        (δ - c * g.dot - g.rel d) (H c d) * TensorProductAlgebra.e P lam (h.inner z d) ∈
        TensorProductAlgebra.degreePiece P lam ν (0 + (δ - c * g.dot - g.rel d) + 0) :=
      SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
        (TensorProductAlgebra.e_mem_degreePiece P lam w) (GradedAlgebra.proj_mem _ _ _))
        (TensorProductAlgebra.e_mem_degreePiece P lam _)
    simpa [H', restrict, scale, h.projQuotientCoeffs_apply] using hmem
  · simp [H', restrict, scale, ew, ← mul_assoc, TensorProductAlgebra.e_mul_self]
  have hscale : ∀ F, h.relationMap P z (h.scale P z ew F) =
      h.scale P z ew (h.relationMap P z F) := fun F => by
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F F' hF hF' => simp only [map_add, hF, hF']
    | single c v =>
      rw [show h.scale P z ew (Finsupp.single c v) = Finsupp.single c fun d => ew * v d by
        simp [scale]; rfl]
      rw [h.relationMap_single, h.relationMap_single, map_sum]
      refine Finset.sum_congr rfl fun d _ => Finsupp.ext fun i => funext fun d' => ?_
      rw [h.scale_iterate_mapDomain, h.apply_iterate_mapDomain, h.apply_iterate_mapDomain]
      split_ifs <;> simp [scale]
  rw [h.relationMap_restrict, hscale, ← h.projQuotientCoeffs_relationMap g hp]
  refine Finsupp.ext fun c => funext fun d => ?_
  simp only [scale, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply,
    h.projQuotientCoeffs_apply]
  rw [GradedAlgebra.proj_of_mem _ (hG.1 c d).1]
  exact (hG.1 c d).2.1

/-- The relations of homogeneous coefficients are homogeneous. -/
theorem relationMap_mem_gradedCoeffs (hp : p ≠ none) {w : Triple ν m} {δ : ℤ}
    {H : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)}
    (hH : H ∈ h.gradedCoeffs g g.rel w δ) :
    h.relationMap P z H ∈ h.gradedCoeffs g g.cycle w δ := by
  refine ⟨fun i d' => ?_, fun h' => absurd h' hp⟩
  rw [← H.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine sum_mem fun c _ => ?_
  rw [h.relationMap_single, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine sum_mem fun d _ => ?_
  rw [h.apply_iterate_mapDomain]
  split_ifs with hi
  · obtain ⟨h1, h2, -⟩ := hH.1 c d
    simp only [scale, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply]
    refine ⟨?_, by rw [← mul_assoc, h2], ?_⟩
    · have hm := SetLike.GradedMul.mul_mem h1
        (h.coord_mem_degreePiece g (g.rel_mem hp d) (i - c) d')
      convert hm using 1
      push_cast [Nat.cast_sub hi]
      ring_nf
    · rw [mul_assoc]
      exact congrArg _ ((h.coord_mem z (h.relation P z d)).1 (i - c) d')
  · exact zero_mem _

end AddsLastStrand

end Canon.Stendhal

end
