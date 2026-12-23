/-
A listed presentation of the group of a horizontal vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Marks

/-!
# The presentation of a horizontal vertex

The generators are the two reflections, then the numbered generators of the base.  The relators
are the squares of the reflections, the exchanges of the reflections by the generators of the base
and the relator of the base, so the listed group is the group of the horizontal model.

## Main definitions

* `LowDimensionalTopology.Fibred.horizontalPresentation`, `LowDimensionalTopology.Fibred.horizontalLetter`.

## Main results

* `LowDimensionalTopology.Fibred.exists_presentationEquiv`,
  `LowDimensionalTopology.Fibred.primrec_horizontalPresentation`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems NormalSurfaces.SeifertClass NormalSurfaces.Conjugacy
open LowDimensionalTopology.Sol (eval gen)
open LowDimensionalTopology.ClosedFibred (surfaceLetters letterIndex)

noncomputable section

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g n : ℕ}

/-- The exchanges of the two reflections by a numbered generator of the base. -/
def exchangeWords (ε : Bool) (r k : ℕ) : List GenWord :=
  bif decide (k < r) || ε then
    [[(k + 2, true), (0, true), (k + 2, false), (0, true)],
      [(k + 2, true), (1, true), (k + 2, false), (1, true)]]
  else
    [[(k + 2, true), (0, true), (k + 2, false), (1, true)],
      [(k + 2, true), (1, true), (k + 2, false), (0, true)]]

/-- The relator of the base behind the two reflections. -/
def baseLetters (ε : Bool) (g r : ℕ) : GenWord :=
  (((List.range r).map fun i => (i + 1, true)) ++ surfaceLetters ε g r).map
    fun p : ℕ × Bool => (p.1 + 1, p.2)

/-- **The presentation of a horizontal vertex.** -/
def horizontalPresentation (ε : Bool) (g n : ℕ) : Presentation :=
  (genCount ε g (0 + n) + 2,
    [[(0, true), (0, true)], [(1, true), (1, true)]] ++
      (List.range (genCount ε g (0 + n))).flatMap (exchangeWords ε (0 + n)) ++
      [baseLetters ε g (0 + n)])

/-- **The elements of the letters in the model.** -/
def horizontalLetter (ε : Bool) (g n : ℕ) : ℕ → HorizontalGroup ε g n
  | 0 => SemidirectProduct.inl (sr 0)
  | 1 => SemidirectProduct.inl (sr 1)
  | k + 2 => if h : k < genCount ε g (0 + n) then SemidirectProduct.inr (orbifoldGen ε g _ ⟨k, h⟩)
      else 1

/-- The relator of the base means the word of the base. -/
theorem eval_baseLetters {H : Type*} [Group H] (f : ℕ → H) (r : ℕ) :
    eval f (baseLetters ε g r) =
      FreeGroup.lift (fun a => f ((genIndex ε g r a : ℕ) + 2)) (baseWord ε g r) := by
  have hshift : ∀ w : GenWord, eval f (w.map fun p => (p.1 + 1, p.2)) =
      eval (fun k => f (k + 1)) w := fun w => by
    induction w with
    | nil => simp
    | cons a l ih =>
      obtain ⟨k, b⟩ := a
      simp [ih]
  have hcones : ∀ l : List ℕ, eval (fun k => f (k + 1)) (l.map fun i => (i + 1, true)) =
      (l.map fun i => f (i + 2)).prod := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [baseLetters, hshift, Sol.eval_append, ClosedFibred.eval_surfaceLetters, hcones, baseWord,
    map_mul, map_list_prod, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [genIndex, cone]

/-- Homomorphisms from the infinite dihedral group agree when they agree on two reflections. -/
theorem dihedral_hom_ext {H : Type*} [Group H] {a b : DihedralGroup 0 →* H}
    (h0 : a (sr 0) = b (sr 0)) (h1 : a (sr 1) = b (sr 1)) : a = b := by
  have hr : ∀ i : ZMod 0, a (r i) = b (r i) := fun i => by
    rw [show (r i : DihedralGroup 0) = (sr 0 * sr 1) ^ (show ℤ from i) by
      rw [sr_mul_sr, sub_zero]; exact (r_one_zpow _).symm, map_zpow, map_zpow, map_mul, map_mul,
      h0, h1]
  refine MonoidHom.ext fun y => ?_
  rcases y with i | i
  · exact hr i
  · rw [show (sr i : DihedralGroup 0) = sr 0 * r i by simp, map_mul, map_mul, h0, hr]

/-- The character of a numbered generator of the base. -/
theorem baseChar_orbifoldGen (k : Fin (genCount ε g (0 + n))) :
    baseChar (orbifoldGen ε g (fun _ => 0) k : HorizontalBase ε g n) =
      bif decide ((k : ℕ) < 0 + n) || ε then 1 else -1 := by
  obtain ⟨a, rfl⟩ := (genIndex ε g (0 + n)).surjective k
  rw [orbifoldGen, Equiv.symm_apply_apply]
  refine (PresentedGroup.toGroup.of _).trans ?_
  rcases a with i | ⟨j, x⟩
  · have hlt : ((genIndex ε g (0 + n) (Sum.inl i)) : ℕ) < 0 + n := by
      simpa [genIndex] using i.2
    rw [decide_eq_true hlt]
    simp [baseSign]
  · have hlt : ¬ ((genIndex ε g (0 + n) (Sum.inr (j, x)) : ℕ) < 0 + n) := by
      simp [genIndex]
    rw [decide_eq_false hlt]
    cases ε <;> simp [baseSign]

/-- The relators hold in the model. -/
theorem eval_horizontalLetter_relator {r : GenWord} (hr : r ∈ (horizontalPresentation ε g n).2) :
    eval (horizontalLetter ε g n) r = 1 := by
  simp only [horizontalPresentation, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hr
  have hsq : ∀ i : ZMod 0, (SemidirectProduct.inl (sr i) : HorizontalGroup ε g n) *
      SemidirectProduct.inl (sr i) = 1 := fun i => by
    rw [← map_mul, sr_mul_self, map_one]
  rcases hr with ((rfl | rfl) | ⟨k, hk, hr⟩) | rfl
  · simp [horizontalLetter, hsq]
  · simp [horizontalLetter, hsq]
  · have hconj : ∀ i : ZMod 0,
        (horizontalLetter ε g n (k + 2)) * SemidirectProduct.inl (sr i) *
          (horizontalLetter ε g n (k + 2))⁻¹ = SemidirectProduct.inl
            (pairMap (bif decide (k < 0 + n) || ε then 1 else -1) (sr i)) := fun i => by
      rw [← baseChar_orbifoldGen ⟨k, hk⟩, ← baseAction_apply,
        SemidirectProduct.inl_aut, horizontalLetter, dif_pos hk, map_inv]
    have h0 : horizontalLetter ε g n 0 = SemidirectProduct.inl (sr 0) := rfl
    have h1 : horizontalLetter ε g n 1 = SemidirectProduct.inl (sr 1) := rfl
    unfold exchangeWords at hr
    cases hb : decide (k < 0 + n) || ε <;> rw [hb] at hr hconj <;>
      simp only [cond_true, cond_false, List.mem_cons, List.not_mem_nil, or_false] at hr hconj <;>
      rcases hr with rfl | rfl <;>
      simp only [Sol.eval_cons, Sol.eval_nil, cond_true, cond_false, mul_one, ← mul_assoc, h0, h1,
        hconj] <;> simp [pairMap, hsq]
  · rw [eval_baseLetters]
    have hf : (fun a => horizontalLetter ε g n ((genIndex ε g (0 + n) a : ℕ) + 2)) = fun a =>
        (SemidirectProduct.inr (PresentedGroup.of a) : HorizontalGroup ε g n) := funext fun a => by
      rw [horizontalLetter, dif_pos (Fin.is_lt _), orbifoldGen]
      simp
    rw [hf, show FreeGroup.lift (fun a =>
        (SemidirectProduct.inr (PresentedGroup.of a) : HorizontalGroup ε g n)) =
        ((SemidirectProduct.inr : HorizontalBase ε g n →* HorizontalGroup ε g n).comp
          (PresentedGroup.mk _)) from
      FreeGroup.ext_hom _ _ fun a => by rw [FreeGroup.lift_apply_of]; rfl,
      MonoidHom.comp_apply]
    rw [show (PresentedGroup.mk _ (baseWord ε g (0 + n)) : HorizontalBase ε g n) = 1 from
      PresentedGroup.one_of_mem (Set.mem_insert _ _), map_one]

/-- **The presentation presents the group of the model.** -/
theorem exists_presentationEquiv (ε : Bool) (g n : ℕ) :
    ∃ e : listedGroup (horizontalPresentation ε g n) ≃* HorizontalGroup ε g n,
      ∀ w, e (listedVal _ w) = eval (horizontalLetter ε g n) w := by
  set P := horizontalPresentation ε g n with hP
  have hzero : ∀ k, P.1 ≤ k → horizontalLetter ε g n k = 1 := fun k hk => by
    simp only [hP, horizontalPresentation] at hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    exact dif_neg (by omega)
  obtain ⟨φ, hφ⟩ := Sol.exists_hom_of_eval (P := P) (horizontalLetter ε g n) hzero
    fun r hr => eval_horizontalLetter_relator hr
  -- the reflections and the generators of the base in the listed group
  have hmem : ∀ r ∈ P.2, eval (gen P) r = 1 := fun r hr => Sol.eval_gen_relator hr
  have hsq0 : gen P 0 * gen P 0 = 1 := by
    simpa using hmem [(0, true), (0, true)] (by simp [hP, horizontalPresentation])
  have hsq1 : gen P 1 * gen P 1 = 1 := by
    simpa using hmem [(1, true), (1, true)] (by simp [hP, horizontalPresentation])
  obtain ⟨μ, ⟨-, hμ0, hμ1⟩, -⟩ := existsUnique_annulusMark (Commute.one_left (gen P 0))
    (Commute.one_left (gen P 1)) hsq0 hsq1
  let δ : DihedralGroup 0 →* listedGroup P := μ.comp (MonoidHom.inr _ _)
  have hδ0 : δ (sr 0) = gen P 0 := hμ0
  have hδ1 : δ (sr 1) = gen P 1 := hμ1
  have hbase : ∀ W ∈ orbifoldRels ε g (fun _ : Fin (0 + n) => 0),
      FreeGroup.lift (fun a => gen P ((genIndex ε g (0 + n) a : ℕ) + 2)) W = 1 := by
    rintro W (rfl | ⟨i, rfl⟩)
    · rw [← eval_baseLetters]
      exact hmem _ (by simp [hP, horizontalPresentation])
    · simp [coneWord]
  let θ : HorizontalBase ε g n →* listedGroup P := PresentedGroup.toGroup hbase
  have hθ : ∀ k : Fin (genCount ε g (0 + n)), θ (orbifoldGen ε g _ k) = gen P ((k : ℕ) + 2) :=
    fun k => (PresentedGroup.toGroup.of hbase).trans (by rw [Equiv.apply_symm_apply])
  have hgen : ∀ (k : Fin (genCount ε g (0 + n))) (i : ℕ), i < 2 →
      θ (orbifoldGen ε g _ k) * δ (sr (i : ZMod 0)) * (θ (orbifoldGen ε g _ k))⁻¹ =
        δ (pairMap (baseChar (orbifoldGen ε g (fun _ => 0) k : HorizontalBase ε g n))
          (sr (i : ZMod 0))) := by
    intro k i hi
    have hw : ∀ w ∈ exchangeWords ε (0 + n) k, eval (gen P) w = 1 := fun w hw => hmem _ (by
      simp only [hP, horizontalPresentation, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inr ⟨k, k.2, hw⟩))
    rw [hθ, baseChar_orbifoldGen]
    have i0 : (gen P 0)⁻¹ = gen P 0 := inv_eq_of_mul_eq_one_right hsq0
    have i1 : (gen P 1)⁻¹ = gen P 1 := inv_eq_of_mul_eq_one_right hsq1
    unfold exchangeWords at hw
    cases hb : decide ((k : ℕ) < 0 + n) || ε <;> rw [hb] at hw <;>
      simp only [cond_true, cond_false, List.forall_mem_cons, Sol.eval_cons, Sol.eval_nil,
        mul_one, ← mul_assoc, mul_eq_one_iff_eq_inv, i0, i1] at hw <;>
      obtain ⟨w0, w1, -⟩ := hw <;>
      interval_cases i <;> simp [pairMap, hδ0, hδ1, w0, w1]
  have hcompat : ∀ x : HorizontalBase ε g n, δ.comp (baseAction ε g n x).toMonoidHom =
      (MulAut.conj (θ x)).toMonoidHom.comp δ := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range fun k => (orbifoldGen ε g (fun _ => 0) k :
        HorizontalBase ε g n)) := by
      rw [show (fun k => (orbifoldGen ε g (fun _ => 0) k : HorizontalBase ε g n)) =
        PresentedGroup.of ∘ (genIndex ε g (0 + n)).symm from rfl, Set.range_comp,
        Equiv.range_eq_univ, Set.image_univ, PresentedGroup.closure_range_of]
      trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine dihedral_hom_ext ?_ ?_
      · simpa [baseAction_apply] using (hgen k 0 two_pos).symm
      · simpa [baseAction_apply] using (hgen k 1 one_lt_two).symm
    | one => ext y; simp
    | mul a b _ _ ha hb =>
      refine MonoidHom.ext fun y => ?_
      have e1 := DFunLike.congr_fun ha (baseAction ε g n b y)
      have e2 := DFunLike.congr_fun hb y
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e1 e2 ⊢
      rw [map_mul, MulAut.mul_apply, e1, e2, map_mul]
      group
    | inv a _ ha =>
      refine MonoidHom.ext fun y => ?_
      have e1 := DFunLike.congr_fun ha ((baseAction ε g n a)⁻¹ y)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MulAut.apply_inv_self] at e1 ⊢
      rw [map_inv, e1, map_inv]
      group
  let ψ : HorizontalGroup ε g n →* listedGroup P := SemidirectProduct.lift δ θ hcompat
  have hψ : ∀ k < P.1, ψ (horizontalLetter ε g n k) = gen P k := by
    intro k hk
    simp only [hP, horizontalPresentation] at hk
    match k with
    | 0 => rw [horizontalLetter, SemidirectProduct.lift_inl, hδ0]
    | 1 => rw [horizontalLetter, SemidirectProduct.lift_inl, hδ1]
    | k + 2 => rw [horizontalLetter, dif_pos (by omega), SemidirectProduct.lift_inr, hθ]
  refine ⟨φ.toMulEquiv ψ (Sol.hom_ext_gen fun k hk => ?_)
    (SemidirectProduct.hom_ext (dihedral_hom_ext ?_ ?_) (PresentedGroup.ext fun a => ?_)),
    fun w => ?_⟩
  · rw [MonoidHom.comp_apply, hφ, hψ k hk]
    rfl
  · simp only [MonoidHom.comp_apply, ψ, SemidirectProduct.lift_inl, hδ0, hφ, MonoidHom.id_apply]
    rfl
  · simp only [MonoidHom.comp_apply, ψ, SemidirectProduct.lift_inl, hδ1, hφ, MonoidHom.id_apply]
    rfl
  · obtain ⟨k, rfl⟩ := (genIndex ε g (0 + n)).symm.surjective a
    change φ (ψ (SemidirectProduct.inr (orbifoldGen ε g (fun _ => 0) k))) = _
    rw [show ψ (SemidirectProduct.inr (orbifoldGen ε g (fun _ => 0) k)) = gen P ((k : ℕ) + 2) from
      (SemidirectProduct.lift_inr _ _ _ _).trans (hθ k), hφ, horizontalLetter, dif_pos k.2]
    rfl
  · show φ (listedVal P w) = _
    rw [Sol.listedVal_eq_eval, Sol.eval, Sol.eval]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (φ.comp (FreeGroup.lift (gen P))) _ fun k => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hφ]) _

/-- The fibre in the letters. -/
theorem eval_horizontalLetter_fibre :
    eval (horizontalLetter ε g n) [(0, true), (1, true)] = horizontalFibre := by
  simp [horizontalLetter, horizontalFibre, ← map_mul]

/-- The mirrors in the letters. -/
theorem eval_horizontalLetter_mirror {k : ℕ} (hk : k < 2) :
    eval (horizontalLetter ε g n) [(k, true)] = horizontalMirror k := by
  interval_cases k <;> simp [horizontalLetter, horizontalMirror]

/-- The ends in the letters. -/
theorem horizontalEnd_letters (j : Fin n) :
    horizontalEnd j annulusGen = eval (horizontalLetter ε g n) [((j : ℕ) + 2, true)] ∧
      horizontalEnd j (1, sr 0) = eval (horizontalLetter ε g n) [(0, true)] ∧
        horizontalEnd j (1, sr 1) = eval (horizontalLetter ε g n) [(1, true)] := by
  have hlt : (j : ℕ) < genCount ε g (0 + n) := by simp only [genCount]; omega
  have hj : orbifoldGen ε g (fun _ : Fin (0 + n) => 0) ⟨(j : ℕ), hlt⟩ =
      (basePeriph j : HorizontalBase ε g n) := by
    rw [orbifoldGen, basePeriph]
    refine congrArg PresentedGroup.of ((Equiv.symm_apply_eq _).2 (Fin.ext ?_))
    simp [genIndex, cone]
  have he : horizontalLetter ε g n ((j : ℕ) + 2) = SemidirectProduct.inr (basePeriph j) := by
    rw [horizontalLetter, dif_pos hlt, hj]
  have h0 : horizontalLetter ε g n 0 = SemidirectProduct.inl (sr 0) := rfl
  have h1 : horizontalLetter ε g n 1 = SemidirectProduct.inl (sr 1) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [he, h0, h1, horizontalEnd, annulusGen]

section Computability

open Primrec

/-- **The presentation is primitive recursive.** -/
theorem primrec_horizontalPresentation :
    Primrec fun q : (Bool × ℕ) × ℕ => horizontalPresentation q.1.1 q.1.2 q.2 := by
  have he : Primrec fun q : (Bool × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hr : Primrec fun q : (Bool × ℕ) × ℕ => 0 + q.2 := nat_add.comp (Primrec.const 0) snd
  have hcount : Primrec fun q : (Bool × ℕ) × ℕ => genCount q.1.1 q.1.2 (0 + q.2) :=
    nat_add.comp hr (nat_mul.comp (snd.comp fst)
      (Primrec.cond he (Primrec.const 2) (Primrec.const 1)))
  have hletter : ∀ (b : Bool) (m : ℕ),
      Primrec fun z : ((Bool × ℕ) × ℕ) × ℕ => (z.2 + m, b) := fun b m =>
    (nat_add.comp snd (Primrec.const m)).pair (Primrec.const b)
  have hrel : ∀ a b : ℕ, Primrec fun z : ((Bool × ℕ) × ℕ) × ℕ =>
      [(z.2 + 2, true), (a, true), (z.2 + 2, false), (b, true)] := fun a b =>
    list_cons.comp (hletter true 2) (list_cons.comp (Primrec.const _)
      (list_cons.comp (hletter false 2) (Primrec.const _)))
  have hex : Primrec₂ fun (q : (Bool × ℕ) × ℕ) k => exchangeWords q.1.1 (0 + q.2) k :=
    (Primrec.cond
      (Primrec.or.comp (Primrec.nat_lt.comp snd (hr.comp fst)).decide (he.comp fst))
      (list_cons.comp (hrel 0 0) (list_cons.comp (hrel 1 1) (Primrec.const [])))
      (list_cons.comp (hrel 0 1) (list_cons.comp (hrel 1 0) (Primrec.const [])))).to₂
  have hsurf : Primrec fun q : (Bool × ℕ) × ℕ => surfaceLetters q.1.1 q.1.2 (0 + q.2) := by
    have hj : Primrec fun z : ((Bool × ℕ) × ℕ) × ℕ => 0 + z.1.2 + z.2 :=
      nat_add.comp (hr.comp fst) snd
    have hu : Primrec fun z : ((Bool × ℕ) × ℕ) × ℕ => 0 + z.1.2 + 2 * z.2 :=
      nat_add.comp (hr.comp fst) (nat_mul.comp (Primrec.const 2) snd)
    have l1 := fun b : Bool => ((succ.comp hu).pair (Primrec.const b))
    have l2 := fun b : Bool => ((succ.comp (succ.comp hu)).pair (Primrec.const b))
    have l := (succ.comp hj).pair (Primrec.const true)
    exact list_flatMap (list_range.comp (snd.comp fst)) (Primrec.cond (he.comp fst)
      (list_cons.comp (l1 true) (list_cons.comp (l2 true) (list_cons.comp (l1 false)
        (list_cons.comp (l2 false) (Primrec.const [])))))
      (list_cons.comp l (list_cons.comp l (Primrec.const [])))).to₂
  have hbase : Primrec fun q : (Bool × ℕ) × ℕ => baseLetters q.1.1 q.1.2 (0 + q.2) :=
    list_map (list_append.comp (list_map (list_range.comp hr) (hletter true 1).to₂) hsurf)
      ((succ.comp (fst.comp snd)).pair (snd.comp snd)).to₂
  exact (nat_add.comp hcount (Primrec.const 2)).pair
    (list_append.comp (list_append.comp (Primrec.const _)
      (list_flatMap (list_range.comp hcount) hex))
      (list_cons.comp hbase (Primrec.const [])))

end Computability

end LowDimensionalTopology.Fibred
