/-
The configuration of a word.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Canon.Lemmas.QuantumGroup.Positivity.Members.Integral
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Places
import Canon.Lemmas.QuantumGroup.Positivity.Word.Cascade
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The configuration of a word

The configuration of a word of weight `ν` is the tower of the weight with an arrow on the first
chains for every arrow of the quiver, whose staircase is that of the word.  A polynomial in `h`
over the coordinates of the first and of the current chain gives a class, and the value of the
class at a flag point is the polynomial with the coordinates of the flag point substituted.

## Main definitions and results

* `QuantumGroup.PositivityRoute.wordArrows`, `QuantumGroup.PositivityRoute.isValidWith_word`
* `QuantumGroup.PositivityRoute.wordMap`, `QuantumGroup.PositivityRoute.polyValue_wordMap`
* `QuantumGroup.PositivityRoute.flagSum_word`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

/-- An arrow of the quiver, with its source and target. -/
abbrev QuiverArrow : Type := Σ p : I × I, Fin (arrows C p.1 p.2)

/-- The numbering of the arrows of the quiver. -/
noncomputable abbrev arrowIndex : QuiverArrow C ≃ Fin (Fintype.card (QuiverArrow C)) :=
  Fintype.equivFin _

omit [Fintype I] in
/-- An arrow joins two different vertices, the smaller one first. -/
theorem QuiverArrow.lt (e : QuiverArrow C) : e.1.1 < e.1.2 := by
  by_contra h
  have h0 : arrows C e.1.1 e.1.2 = 0 := by simp [arrows, h]
  exact absurd e.2.2 (by omega)

omit [Fintype I] in
/-- The staircase of a word grows. -/
theorem stair_mono (w : Word ν) (i k : I) [Fintype I] {r r' : Fin (ν i)} (h : r ≤ r') :
    stair w.1 i k r ≤ stair w.1 i k r' := by
  by_contra hlt
  have hs : stair w.1 i k r' < ν k :=
    lt_of_lt_of_le (not_le.1 hlt) ((stair_le_count _ _ _ _).trans_eq (w.2 k))
  have h1 := (lt_stair_iff w i k r ⟨_, hs⟩).1 (not_le.1 hlt)
  have h2 : place w ⟨i, r⟩ ≤ place w ⟨i, r'⟩ := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (place_lt_place w h).le
  exact lt_irrefl _ ((lt_stair_iff w i k r' ⟨_, hs⟩).2 (h1.trans_le h2))

/-- The arrows of the configuration of a word. -/
noncomputable abbrev wordArrows (w : Word ν) (N : ℕ) (a : Fin (Fintype.card (QuiverArrow C))) :
    (Stage.tower ν N).config.Arrow where
  srcBlock := ((arrowIndex C).symm a).1.1
  tgtBlock := ((arrowIndex C).symm a).1.2
  srcLen := ν ((arrowIndex C).symm a).1.1
  tgtLen := ν ((arrowIndex C).symm a).1.2
  src := (Stage.tower ν N).first _
  tgt := (Stage.tower ν N).first _
  stair := Fin.cases 0 fun r =>
    ⟨stair w.1 ((arrowIndex C).symm a).1.1 ((arrowIndex C).symm a).1.2 r,
      Nat.lt_succ_of_le ((stair_le_count _ _ _ _).trans_eq (w.2 _))⟩

/-- The first chain gains one coordinate at every level. -/
theorem Stage.IsGood.first_step {S : Stage ν N} (hS : S.IsGood)
    {pick : Fin S.numNodes → I × Fin N} (hp : S.config.IsPick pick) (i : I) (r : Fin (ν i)) :
    S.config.upSet pick i (S.first i r.castSucc) ⊆ S.config.upSet pick i (S.first i r.succ) ∧
      #(S.config.upSet pick i (S.first i r.castSucc)) + 1 =
        #(S.config.upSet pick i (S.first i r.succ)) := by
  rw [hS.upSet_first pick hp, hS.upSet_first pick hp]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Stage.mem_levelSet] at hx ⊢
    exact ⟨hx.1, fun s hs => hx.2 s (by simp at hs ⊢; omega)⟩
  · have hinj := hS.start_injective pick hp i
    have h0 := Stage.card_levelSet hinj (r.castSucc : ℕ)
    have h1 := Stage.card_levelSet hinj (r.succ : ℕ)
    have := r.2
    simp only [Fin.val_castSucc, Fin.val_succ] at h0 h1 ⊢
    omega

theorem monotone_cases {n m : ℕ} {f : Fin n → Fin (m + 1)} (hf : Monotone f) :
    Monotone (Fin.cases 0 f : Fin (n + 1) → Fin (m + 1)) := by
  intro x y h
  induction x using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ x =>
    induction y using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos x))
    | succ y => simpa using hf (Fin.succ_le_succ_iff.1 h)

/-- The configuration of a word is valid. -/
theorem isValidWith_word (w : Word ν) :
    (Stage.tower ν N).config.IsValidWith (wordArrows C w N) where
  valid := Stage.isGood_tower.valid
  arrow a := by
    have hg := Stage.isGood_tower (ν := ν) (N := N)
    exact
    { ne := (QuiverArrow.lt C _).ne
      stair_zero := rfl
      stair_mono := monotone_cases fun r r' h => Fin.le_def.2 (stair_mono w _ _ h)
      src_last := hg.first_last _
      tgt_last := hg.first_last _
      src_block := hg.first_block ((arrowIndex C).symm a).1.1
      tgt_block := hg.first_block ((arrowIndex C).symm a).1.2
      src_step := fun _ hp r => hg.first_step hp ((arrowIndex C).symm a).1.1 r
      tgt_step := fun _ hp r => hg.first_step hp ((arrowIndex C).symm a).1.2 r }

variable (ν N) in
/-- The classes of the coordinates of the first and of the current chain. -/
noncomputable def coordClass :
    Var ν ⊕ Var ν → MvPolynomial (Stage.tower ν N).config.Gen ℝ :=
  Sum.elim
    (fun v => (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).first v.1 v.2.castSucc) -
      (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).first v.1 v.2.succ))
    fun v => (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).chain v.1 v.2.castSucc) -
      (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).chain v.1 v.2.succ)

variable (ν N) in
/-- The class of a polynomial in the line layer over the two sets of coordinates. -/
noncomputable def wordMap : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) →ₐ[ℝ]
    MvPolynomial (Stage.tower ν N).config.Gen ℝ :=
  Polynomial.aevalTower (MvPolynomial.aeval (coordClass ν N))
    (MvPolynomial.X (Sum.inr (Sum.inr ())))

@[simp] theorem wordMap_X :
    wordMap ν N Polynomial.X = MvPolynomial.X (Sum.inr (Sum.inr ())) :=
  Polynomial.aevalTower_X _ _

@[simp] theorem wordMap_C (q : MvPolynomial (Var ν ⊕ Var ν) ℝ) :
    wordMap ν N (Polynomial.C q) = MvPolynomial.aeval (coordClass ν N) q :=
  Polynomial.aevalTower_C _ _ q

variable (ν N) in
/-- The parameters of the coordinates in the field of the localisation sums. -/
noncomputable abbrev scalarCoord (k : ℕ) :
    I × Fin N → (Stage.tower ν N).config.Scalar k := fun x =>
  (Stage.tower ν N).config.toScalar k (MvPolynomial.X (Sum.inl x))

theorem scalarCoord_injective (k : ℕ) : Function.Injective (scalarCoord ν N k) :=
  fun _ _ h => Sum.inl_injective (MvPolynomial.X_injective
    (IsFractionRing.injective _ _ h))

variable {k : ℕ}

omit [Fintype I] in
/-- Two consecutive level sets differ in the coordinate of the level. -/
theorem levelSet_sdiff [Fintype I] {z : Var ν → Fin N} {i : I}
    (hz : Function.Injective fun s => z ⟨i, s⟩) (r : Fin (ν i)) :
    levelSet z i r.succ \ levelSet z i r.castSucc = {(i, z ⟨i, r⟩)} := by
  ext ⟨j, x⟩
  simp only [mem_sdiff, Stage.mem_levelSet, Fin.val_succ, Fin.val_castSucc, mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, h⟩, h'⟩
    simp only [true_and, not_forall, not_not] at h'
    obtain ⟨s, hs, rfl⟩ := h'
    rcases Nat.lt_or_eq_of_le hs with hlt | he
    · exact absurd rfl (h s hlt)
    · rw [show r = s from Fin.ext he]
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, fun s hs h => by have := congrArg Fin.val (hz h); omega⟩,
      fun h => h.2 r le_rfl rfl⟩

/-- Along a chain with given level sets the class drops by the coordinate of the level. -/
theorem chern_chain_sub {S : Stage ν N} (hS : S.IsGood) {pick : Fin S.numNodes → I × Fin N}
    {ch : ∀ i, Fin (ν i + 1) → Option (Fin S.numNodes)} {z : Var ν → Fin N}
    (hch : ∀ i r, S.config.upSet pick i (ch i r) = levelSet z i r)
    (hb : ∀ i r s, ch i r = some s → S.nodeBlock s = i)
    (hz : ∀ i, Function.Injective fun s => z ⟨i, s⟩) (v : Var ν) :
    (S.config.chern pick v.1 (ch v.1 v.2.castSucc) : MvPolynomial (S.config.Param k) ℝ) -
        S.config.chern pick v.1 (ch v.1 v.2.succ) = MvPolynomial.X (Sum.inl (v.1, z v)) := by
  rw [Configuration.chern_sub_chern _ _ _ ?_ (Configuration.upSet_subset_blockSet hS.valid pick
    (hb v.1 _)), hch, hch, levelSet_sdiff (hz v.1), sum_singleton]
  rw [hch, hch]
  intro x hx
  rw [Stage.mem_levelSet] at hx ⊢
  exact ⟨hx.1, fun s hs => hx.2 s (by simp at hs ⊢; omega)⟩

theorem polyValue_nodeClass {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
    (c : Configuration X V) (p : c.FlagPoint) {v : V} {o : Option (Fin c.numNodes)}
    (ho : ∀ s, o = some s → c.nodeBlock s = v) :
    c.polyValue k p (c.nodeClass o) = Polynomial.C (c.toScalar k (c.chern p.1.2 v o)) := by
  cases o with
  | none => simp [Configuration.nodeClass, Configuration.chern, Configuration.upSet]
  | some s =>
    obtain rfl := ho s rfl
    simp [Configuration.nodeClass, Configuration.polyValue, Configuration.nodeValue]

variable (p : (Stage.tower ν N).config.FlagPoint)

/-- The value at a flag point of the class of a coordinate. -/
theorem polyValue_coordClass (v : Var ν ⊕ Var ν) :
    (Stage.tower ν N).config.polyValue k p (coordClass ν N v) =
      Polynomial.C (Sum.elim (fun v : Var ν => scalarCoord ν N k
          (v.1, (Stage.tower ν N).start p.1.2 v))
        (fun v : Var ν => scalarCoord ν N k (v.1, (Stage.tower ν N).pos p.1.2 v)) v) := by
  have hg := Stage.isGood_tower (ν := ν) (N := N)
  have hp := p.2.2.1
  rcases v with v | v <;>
    simp only [coordClass, Sum.elim_inl, Sum.elim_inr, map_sub]
  · rw [polyValue_nodeClass _ p (hg.first_block v.1 _),
      polyValue_nodeClass _ p (hg.first_block v.1 _),
      ← map_sub, ← map_sub,
      chern_chain_sub hg (hg.upSet_first _ hp) hg.first_block (hg.start_injective _ hp)]
  · rw [polyValue_nodeClass _ p (hg.chain_block v.1 _),
      polyValue_nodeClass _ p (hg.chain_block v.1 _),
      ← map_sub, ← map_sub,
      chern_chain_sub hg (hg.upSet_chain _ hp) hg.chain_block (hg.pos_injective _ hp)]

/-- The value at a flag point of the class of a polynomial: substitute the coordinates. -/
theorem polyValue_wordMap (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    (Stage.tower ν N).config.polyValue k p (wordMap ν N f) =
      f.map (evalPair (scalarCoord ν N k) ((Stage.tower ν N).start p.1.2)
        ((Stage.tower ν N).pos p.1.2)).toRingHom := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, wordMap_X,
      wordMap_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 1
    · induction a using MvPolynomial.induction_on with
      | C r => simp [evalPair, Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℝ
          ((Stage.tower ν N).config.Scalar k) (Polynomial ((Stage.tower ν N).config.Scalar k))]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f v hf =>
        simp only [map_mul, MvPolynomial.aeval_X, polyValue_coordClass, hf]
        congr 1
        simp [evalPair]
    · simp [Configuration.polyValue]

variable (ν N k) in
/-- The weighted sum over the flag points is the weighted sum over the choices of the tower. -/
theorem flagSum_word
    (G : (Fin (Stage.tower ν N).numNodes → I × Fin N) → (Stage.tower ν N).config.Scalar k) :
    Configuration.flagSum (c := (Stage.tower ν N).config) (k := k) (fun p => G p.1.2) =
      (Stage.tower ν N).total (scalarCoord ν N k) G := by
  classical
  rw [Configuration.flagSum, Stage.total]
  refine sum_bij' (fun p _ => p.1.2) (fun q hq => ⟨(Fin.elim0, q), fun g => g.elim0,
    (mem_filter.1 hq).2, fun g => g.elim0, fun g => g.elim0⟩) (fun p _ => ?_)
    (fun q _ => mem_univ _)
    (fun p _ => Subtype.ext (Prod.ext (funext fun g => g.elim0) rfl)) (fun q _ => rfl) fun p _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, p.2.2.1⟩
  · have h1 : (Stage.tower ν N).config.flagPinned k p = 1 := by simp [Configuration.flagPinned]
    have h2 : (Stage.tower ν N).config.toScalar k ((Stage.tower ν N).config.flagTangent k p) =
        ∏ r, (Stage.tower ν N).weight (scalarCoord ν N k) p.1.2 r := by
      simp only [Configuration.flagTangent, Stage.weight, map_mul, map_prod, map_sub]
      simp
    rw [h1, h2, map_one, mul_one]

end QuantumGroup.PositivityRoute
