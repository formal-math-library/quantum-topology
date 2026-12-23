import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Rung
import Canon.Lemmas.Subfactor.LabelExhaustion
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.TensorPowerSnoc
import Canon.PrincipalGraph.Dynkin

/-!
# The principal graph of a twisted corner

For a twisted corner of `N` in `M` with semisimple tensor powers and a map `E : M → N` of
bimodules that is nonzero on both corners, the simple `N`-`N` bimodules are classified by a degree
in `ℤ` and the simple `N`-`M` bimodules by the degree of their rung, every integer occurs, and
the rung of degree `j` is joined to the degrees `j` and `j + 1`: the principal graph is the
two-sided infinite path.

## Main results

* `SmallIndexSubfactors.TwistedCorner.exists_hasDegree_mem`, `exists_isRung_mem`
* `SmallIndexSubfactors.TwistedCorner.isomorphic_dynkinAInftyInfty`
-/

open scoped TensorProduct
open MulOpposite Subfactor CategoryTheory

namespace SmallIndexSubfactors

namespace TwistedCorner

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M} (D : TwistedCorner N)

variable (N) in
/-- Adding a factor to a tensor power, as a pairing. -/
noncomputable def snocPairing (k : ℕ) :
    Pairing N (TensorPowerSucc N k) (TensorPowerSucc N (k + 1)) where
  toFun z m := TensorPowerSucc.snoc N k z m
  add_right _ := map_add _
  left a z m := TensorPowerSucc.snoc_tmul_one_smul N k (a : M) z m
  balanced z a m := TensorPowerSucc.snoc_one_tmul_smul N k a z m
  right z m a := TensorPowerSucc.snoc_mul N k z m (a : M)

/-- The class of `1` has degree zero. -/
theorem hasDegree_mk_one : D.HasDegree 0 (TensorPowerSucc.mk N 0 1) := by
  have hne : TensorPowerSucc.mk N 0 1 ≠ 0 := fun h => by
    have h1 := TensorPowerSucc.zeroEquiv_mk_one N
    rw [h, map_zero] at h1
    exact D.p_ne_one ((one_mul D.p).symm.trans (by rw [← h1, zero_mul]))
  refine (hasDegree_natCast (n := 0)).2 ⟨hne, by rw [e_zero, lAct_one], fun a => ?_⟩
  rw [pow_zero_apply, rAct_eq_rMul, lAct_eq, rMul]
  refine (TensorPowerSucc.zeroEquiv N).injective ?_
  rw [TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_tmul_smul,
    TensorPowerSucc.zeroEquiv_mk_one, one_mul, one_mul, mul_one, mul_one]

/-- Every vector of the tensor power with one factor is a right multiple of the class of `1`. -/
theorem exists_rMul_mk_one (z : TensorPowerSucc N 0) :
    ∃ m, rMul (TensorPowerSucc.mk N 0 1) m = z :=
  ⟨TensorPowerSucc.zeroEquiv N z, (TensorPowerSucc.zeroEquiv N).injective (by
    rw [rMul, TensorPowerSucc.zeroEquiv_tmul_smul, TensorPowerSucc.zeroEquiv_mk_one, one_mul,
      one_mul])⟩

theorem exists_hasDegree_one [IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)]
    (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    ∃ (l : ℤ) (ξ : TensorPowerSucc N 0), ξ ∈ S ∧ D.HasDegree l ξ := by
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (M := TensorPowerSucc N 0) (N := ↥S) (P := ↥S) S.subtype S.injective_subtype LinearMap.id
  let F : Pairing N (TensorPowerSucc N 0) S :=
    { toFun := fun z m => r (rMul z m)
      add_right := fun z m m' => by rw [rMul_add, map_add]
      left := fun a z m => by rw [rMul_lAct]; exact r.map_smul _ _
      balanced := fun z a m => by rw [rMul_rAct]
      right := fun z m a => by rw [← rAct_rMul]; exact r.map_smul _ _ }
  have := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥S
  obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
  obtain ⟨m, hm⟩ := exists_rMul_mk_one (x : TensorPowerSucc N 0)
  obtain ⟨l, η, hη⟩ := F.exists_hasDegree (a := 1) (m := m) D.hasDegree_mk_one (by
    rw [orbit_one]
    show r (rMul _ m) ≠ 0
    rw [hm]
    exact fun h0 => hx ((LinearMap.congr_fun hr x).symm.trans h0))
  exact ⟨l, η, η.2, hasDegree_coe.2 hη⟩

/-- A nonzero map out of `T ⊗_N M` gives the target a degree, as soon as `T` has one. -/
theorem exists_hasDegree_of_hom {T T' : SubBimodule N N N}
    [IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.obj] {l : ℤ} {ξ : T.obj} (hd : D.HasDegree l ξ)
    {f : bimodTensor T.obj (algBimod N.val N.val) ⟶ T'.obj} (hf : f ≠ 0) :
    ∃ (l' : ℤ) (η : T'.obj), D.HasDegree l' η := by
  obtain ⟨x, y, hxy⟩ : ∃ (x : T.obj) (y : algBimod N.val N.val),
      f.hom (bimodTensor.tmul x y) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (bimodTensor.hom_ext fun x y => by rw [hcon x y]; rfl)
  obtain ⟨y, rfl⟩ := (algBimod.equiv N.val N.val).surjective y
  let F : Pairing N T.obj T'.obj :=
    { toFun := fun x m => f.hom (bimodTensor.tmul x (algBimod.equiv N.val N.val m))
      add_right := fun x m m' => by rw [map_add, bimodTensor.tmul_add, map_add]
      left := fun a x m => by
        show f.hom (bimodTensor.tmul ((a ⊗ₜ[ℂ] op (1 : N)) • x) _) = _
        rw [op_one, ← bimodTensor.left_smul_tmul, map_smul]
        rfl
      balanced := fun x a m => by
        show f.hom (bimodTensor.tmul (((1 : N) ⊗ₜ[ℂ] op a) • x) _) = _
        rw [bimodTensor.tmul_balanced, algBimod.smul_equiv]
        simp
      right := fun x m a => by
        show _ = ((1 : N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • f.hom (bimodTensor.tmul x _)
        rw [← map_smul, bimodTensor.smul_tmul, algBimod.smul_equiv,
          ← Algebra.TensorProduct.one_def, one_smul]
        simp }
  obtain ⟨a, rfl⟩ := hd.exists_orbit_eq x
  exact F.exists_hasDegree (m := y) hd hxy

section Exhaust

variable (hss : ∀ k : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
include hss

/-- **Every simple `N`-`N` bimodule in the tensor powers has a degree.** -/
theorem exists_hasDegree_mem (T : SubBimodule N N N)
    (hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2) :
    ∃ (l : ℤ) (ξ : TensorPower N T.1), ξ ∈ T.2 ∧ D.HasDegree l ξ := by
  refine SubBimodule.forall_of_closed hss
    (fun T => ∃ (l : ℤ) (ξ : TensorPower N T.1), ξ ∈ T.2 ∧ D.HasDegree l ξ) ?_ ?_ T hT
  · rintro ⟨k, S⟩ (rfl : k = 1) hS
    have := hss 0
    exact exists_hasDegree_one D S hS
  · rintro T T' hT ⟨l, ξ, hξ, hd⟩ - ⟨f, hf⟩
    have : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.obj := hT
    obtain ⟨l', η, hη⟩ := exists_hasDegree_of_hom D (T := T) (T' := T') (ξ := (⟨ξ, hξ⟩ : T.2))
      (hasDegree_coe.1 hd : D.HasDegree l (⟨ξ, hξ⟩ : T.2)) (f := f) hf
    exact ⟨l', (η : T'.2).1, (η : T'.2).2,
      hasDegree_coe.2 (hη : D.HasDegree l' (η : T'.2))⟩

/-- **Every simple `N`-`M` bimodule in the tensor powers has a rung.** -/
theorem exists_isRung_mem (S : SubBimodule N N ⊤)
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S.2) :
    ∃ (j : ℤ) (η : TensorPower N S.1), η ∈ S.2 ∧ D.IsRung j η := by
  have := hss S.1.natPred
  obtain ⟨V, hV, hVS⟩ : ∃ V, IsAtom V ∧ V ≤ restrictRight N N S.2 := by
    refine (IsAtomic.eq_bot_or_exists_atom_le (restrictRight N N S.2)).resolve_left fun h0 => ?_
    refine (isSimpleModule_iff_isAtom.1 hS).1 ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
    exact (Submodule.mem_bot _).1 (h0 ▸ hz : z ∈ (⊥ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) _))
  obtain ⟨l, ξ, hξ, hd⟩ := exists_hasDegree_mem D hss ⟨S.1, V⟩ (isSimpleModule_iff_isAtom.2 hV)
  have hξS : ξ ∈ S.2 := hVS hξ
  by_cases hp : rMul ξ D.p = 0
  · have hne : rMul ξ D.vs ≠ 0 := fun h0 => hd.ne_zero (by
      rw [← rMul_add_rMul_one_sub (D := D) ξ, hp, ← rMul_one_sub_eq, h0, zero_rMul, add_zero])
    obtain ⟨η, hη, hdη⟩ := (mulPairing N S.1.natPred).exists_hasDegree_vs hd hne
    refine ⟨l - 1, η, span_le_of_mem (rMul_mem hξS D.vs) hη, hdη, ?_⟩
    exact rMul_eq_self_of_mem_span D.p_comm
      (show rMul (rMul ξ D.vs) D.p = rMul ξ D.vs by rw [rMul_rMul, D.vs_p]) hη
  · exact ⟨l, rMul ξ D.p, rMul_mem hξS D.p,
      (mulPairing N S.1.natPred).hasDegree_comm hd D.p_comm hp, by rw [rMul_rMul, D.p_idem]⟩

end Exhaust

section Onto

variable {E : M →ₗ[ℂ] M} (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) (hp : E D.p = s • 1) (hq : E (1 - D.p) = s' • 1)

include hEl in
/-- A vector stays nonzero after a factor is added on which `E` is a nonzero scalar. -/
theorem snoc_ne_zero {k : ℕ} {ξ : TensorPowerSucc N k} (hξ : ξ ≠ 0) {w : M} {c : ℂ} (hc : c ≠ 0)
    (hw : E w = c • 1) : TensorPowerSucc.snoc N k ξ w ≠ 0 := by
  have hsmul : ∀ (c : ℂ) (y : TensorPowerSucc N k) (m : M), rMul y (c • m) = c • rMul y m :=
    fun c y m => by rw [rMul, rMul, op_smul, TensorProduct.tmul_smul, smul_assoc]
  let f : TensorPowerSucc N k →ₗ[ℂ] M →ₗ[ℂ] TensorPowerSucc N k :=
    LinearMap.mk₂ ℂ (fun y x => rMul y (E x)) (fun y y' x => add_rMul y y' _)
      (fun c y x => smul_comm _ c y) (fun y x x' => by rw [map_add, rMul_add])
      (fun c y x => by rw [map_smul, hsmul])
  intro h0
  have h1 := TensorPowerSucc.snocLift_snoc N k f (fun a y x => by
    show rMul (rMul y (a : M)) (E x) = rMul y (E ((a : M) * x))
    rw [rMul_rMul, hEl _ a.2]) ξ w
  rw [h0, map_zero] at h1
  have h2 : c • ξ = 0 := by
    rw [h1]
    show c • ξ = rMul ξ (E w)
    rw [hw, hsmul, rMul_one]
  exact hξ ((smul_eq_zero.1 h2).resolve_left hc)

variable {D}

include hEl hs hp in
/-- Every degree is the degree of a rung, one factor higher. -/
theorem exists_isRung_of_hasDegree {n : ℤ} {k : ℕ} {ξ : TensorPowerSucc N k}
    (h : D.HasDegree n ξ) : ∃ η : TensorPowerSucc N (k + 1), D.IsRung n η := by
  refine ⟨TensorPowerSucc.snoc N k ξ D.p,
    (snocPairing N k).hasDegree_comm h D.p_comm (snoc_ne_zero hEl h.ne_zero hs hp), ?_⟩
  rw [rMul, ← TensorPowerSucc.snoc_mul, D.p_idem]

include hEl hs hs' hp hq in
/-- **Every integer is a degree.** -/
theorem exists_hasDegree (n : ℤ) :
    ∃ (k : ℕ) (ξ : TensorPowerSucc N k), D.HasDegree n ξ := by
  induction n using Int.induction_on with
  | zero => exact ⟨0, _, D.hasDegree_mk_one⟩
  | succ i ih =>
    obtain ⟨k, ξ, h⟩ := ih
    obtain ⟨η, hη⟩ := exists_isRung_of_hasDegree hEl hs hp h
    exact ⟨k + 1, _, hη.hasDegree_v⟩
  | pred i ih =>
    obtain ⟨k, ξ, h⟩ := ih
    have hne := snoc_ne_zero hEl h.ne_zero hs' hq
    obtain ⟨η, -, hη⟩ := (mulPairing N (k + 1)).exists_hasDegree_vs
      ((snocPairing N k).hasDegree_comm h D.one_sub_p_comm hne) (fun h0 => hne (by
        show TensorPowerSucc.snoc N k ξ (1 - D.p) = 0
        rw [show (1 - D.p) = (1 - D.p) * D.vs * D.v by
          rw [mul_assoc, D.vs_v, sub_mul, one_mul, mul_sub, mul_one, D.p_idem, sub_self, sub_zero],
          TensorPowerSucc.snoc_mul, TensorPowerSucc.snoc_mul]
        change rMul (rMul (TensorPowerSucc.snoc N k ξ (1 - D.p)) D.vs) D.v = 0
        rw [show rMul (TensorPowerSucc.snoc N k ξ (1 - D.p)) D.vs = 0 from h0, zero_rMul]))
    exact ⟨k + 1, η, hη⟩

end Onto

/-- The position of a label on the path: twice the degree of an `N`-`N` bimodule, one more than
twice the degree of the rung of an `N`-`M` bimodule. -/
def HasPosition (D : TwistedCorner N) : Label N N → ℤ → Prop
  | Sum.inl T, n => ∃ (l : ℤ) (ξ : TensorPower N T.1), ξ ∈ T.2 ∧ D.HasDegree l ξ ∧ n = 2 * l
  | Sum.inr S, n => ∃ (j : ℤ) (η : TensorPower N S.1), η ∈ S.2 ∧ D.IsRung j η ∧ n = 2 * j + 1

variable {D}

theorem exists_hasPosition
    (hss : ∀ k : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    {L : Label N N} (hL : L.IsIrreducible) : ∃ n, HasPosition D L n := by
  cases L with
  | inl T =>
    obtain ⟨l, ξ, hξ, h⟩ := exists_hasDegree_mem D hss T hL
    exact ⟨_, l, ξ, hξ, h, rfl⟩
  | inr S =>
    obtain ⟨j, η, hη, h⟩ := exists_isRung_mem D hss S hL
    exact ⟨_, j, η, hη, h, rfl⟩

theorem hasPosition_iso {L L' : Label N N} (hL : L.IsIrreducible) (hL' : L'.IsIrreducible)
    {n n' : ℤ} (h : HasPosition D L n) (h' : HasPosition D L' n') : L.Iso L' ↔ n = n' := by
  cases L with
  | inl T =>
    obtain ⟨l, ξ, hξ, hd, rfl⟩ := h
    cases L' with
    | inl T' =>
      obtain ⟨l', ξ', hξ', hd', rfl⟩ := h'
      have : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 := hL
      have : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T'.2 := hL'
      refine ⟨fun ⟨g⟩ => ?_, fun he => ?_⟩
      · have h1 : D.HasDegree l (g ⟨ξ, hξ⟩) :=
          HasDegree.map (X := T.2) (Y := T'.2) (f := (g : T.2 →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T'.2))
          (hasDegree_coe.1 hd : D.HasDegree l (⟨ξ, hξ⟩ : T.2))
            fun h0 => hd.ne_zero (congrArg Subtype.val (g.map_eq_zero_iff.1 h0))
        rw [degree_unique h1 (hasDegree_coe.1 hd' : D.HasDegree l' (⟨ξ', hξ'⟩ : T'.2))]
      · obtain rfl : l = l' := by omega
        exact TwistedCorner.nonempty_linearEquiv
          (hasDegree_coe.1 hd : D.HasDegree l (⟨ξ, hξ⟩ : T.2))
          (hasDegree_coe.1 hd' : D.HasDegree l (⟨ξ', hξ'⟩ : T'.2))
    | inr S' =>
      obtain ⟨j, η, -, -, rfl⟩ := h'
      exact ⟨False.elim, fun he => by omega⟩
  | inr S =>
    obtain ⟨j, η, hη, hd, rfl⟩ := h
    cases L' with
    | inl T' =>
      obtain ⟨l, ξ, -, -, rfl⟩ := h'
      exact ⟨False.elim, fun he => by omega⟩
    | inr S' =>
      obtain ⟨j', η', hη', hd', rfl⟩ := h'
      refine ⟨fun ⟨g⟩ => ?_, fun he => ?_⟩
      · rw [IsRung.eq_of_linearEquiv hL' g hd hη hd' hη']
      · obtain rfl : j = j' := by omega
        exact IsRung.nonempty_linearEquiv hL hL' hd hη hd' hη'

theorem edges_eq_adj {L L' : Label N N} (hL : L.IsIrreducible) (hL' : L'.IsIrreducible)
    {n n' : ℤ} (h : HasPosition D L n) (h' : HasPosition D L' n') :
    PointedGraph.dynkinAInftyInfty.adj n n' = L.edges L' := by
  have key : ∀ {S : SubBimodule N N ⊤} {T : SubBimodule N N N} {m m' : ℤ},
      IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S.2 →
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T.2 → HasPosition D (Sum.inr S) m →
      HasPosition D (Sum.inl T) m' →
      (Label.edges (Sum.inr S) (Sum.inl T) : ℕ) = if m' + 1 = m ∨ m + 1 = m' then 1 else 0 := by
    rintro S T _ _ hS hT ⟨j, η, hη, hd, rfl⟩ ⟨l, ξ, hξ, hd', rfl⟩
    refine (hd.finrank_restrictRight_linearMap hS hη hT hd' hξ).trans ?_
    split_ifs <;> omega
  have hadj : ∀ a b : ℤ, PointedGraph.dynkinAInftyInfty.adj a b =
      if a + 1 = b ∨ b + 1 = a then 1 else 0 := fun a b => by
    simp only [PointedGraph.dynkinAInftyInfty, PointedGraph.ofSimpleGraph,
      SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
    split_ifs <;> omega
  rw [hadj]
  cases L with
  | inl T =>
    cases L' with
    | inl T' =>
      obtain ⟨l, ξ, -, -, rfl⟩ := h
      obtain ⟨l', ξ', -, -, rfl⟩ := h'
      exact if_neg (by omega)
    | inr S' => exact (key hL' hL h' h).symm
  | inr S =>
    cases L' with
    | inl T' => rw [key hL hL' h h']; simp only [or_comm]
    | inr S' =>
      obtain ⟨j, η, -, -, rfl⟩ := h
      obtain ⟨j', η', -, -, rfl⟩ := h'
      exact if_neg (by omega)

/-- **The principal graph of a twisted corner is the two-sided infinite path.** -/
theorem isomorphic_dynkinAInftyInfty (D : TwistedCorner N)
    (hss : ∀ k : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    {E : M →ₗ[ℂ] M} (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) (hp : E D.p = s • 1) (hq : E (1 - D.p) = s' • 1)
    {V : Type v} {Γ : PointedGraph V} (hΓ : Subfactor.IsPrincipalGraph N Γ) :
    Γ.Isomorphic PointedGraph.dynkinAInftyInfty := by
  obtain ⟨-, X, ⟨hirr, hinj, hsurj, hadj⟩, hbase⟩ := hΓ
  choose pos hpos using fun v => exists_hasPosition (D := D) hss (hirr v)
  have honto : ∀ n : ℤ, ∃ L : Label N N, L.IsIrreducible ∧ HasPosition D L n := fun n => by
    obtain ⟨l, rfl | rfl⟩ : ∃ l, n = 2 * l ∨ n = 2 * l + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨k, ξ, h⟩ := exists_hasDegree (D := D) hEl hs hs' hp hq l
      exact ⟨Sum.inl ⟨k.succPNat, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {ξ}⟩,
        TwistedCorner.isSimpleModule_span h, l, ξ, Submodule.mem_span_singleton_self ξ, h, rfl⟩
    · obtain ⟨k, ξ, h⟩ := exists_hasDegree (D := D) hEl hs hs' hp hq l
      obtain ⟨η, hη⟩ := exists_isRung_of_hasDegree hEl hs hp h
      exact ⟨Sum.inr ⟨(k + 1).succPNat,
          Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}⟩,
        hη.isSimpleModule_span, l, η, Submodule.mem_span_singleton_self η, hη, rfl⟩
  have hbij : Function.Bijective pos := by
    refine ⟨fun v w hvw => hinj v w ((hasPosition_iso (hirr v) (hirr w) (hpos v) (hpos w)).2 hvw),
      fun n => ?_⟩
    obtain ⟨L, hL, hn⟩ := honto n
    obtain ⟨v, hv⟩ := hsurj L hL
    exact ⟨v, ((hasPosition_iso hL (hirr v) hn (hpos v)).1 hv).symm⟩
  refine ⟨Equiv.ofBijective pos hbij, ?_, fun v w => ?_⟩
  · have h1 : D.HasDegree 0 (TensorPower.mk N 1 1) := D.hasDegree_mk_one
    have hb : HasPosition D (Sum.inl ⟨1, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
        {TensorPower.mk N 1 1}⟩) 0 :=
      ⟨0, _, Submodule.mem_span_singleton_self _, h1, rfl⟩
    exact (hasPosition_iso (L' := Sum.inl (unitSubBimodule N N N)) (hirr _)
      (TwistedCorner.isSimpleModule_span h1) (hpos _) hb).1 hbase
  · rw [hadj]
    exact edges_eq_adj (hirr v) (hirr w) (hpos v) (hpos w)

end TwistedCorner

end SmallIndexSubfactors
