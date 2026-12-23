/-
Functor-like data on chord diagrams comes from an associator by substituting for chords.
-/
import Canon.Lemmas.StrandChord.Substitution.Pull
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lemmas.RingTheory.GradedCompletionExpDiff

/-!
# Functor-like data comes from an associator

Let `a` be a symmetric element on two strands whose first term is the chord and let `Φ` be an
element on three strands satisfying strong invertibility, skew symmetry, the pentagon relation
and the hexagon relation with the crossing `exp (a / 2)`.  If an associator exists, then `a` is
additive under doubling of a strand and `Φ` is the image of an associator under the substitution
of `a` for chords (`StrandChord.exists_isAssociator_subst_eq`).

The additivity is proved degree by degree.  When it holds below degree `n`, the truncation `b` of
`a` can be substituted for chords, and the preimage of `Φ` is an associator below degree `n`,
hence agrees there with an associator.  The defect of additivity in degree `n` is then a multiple
of a combination that changes sign under the exchange of the last two strands, by skew symmetry,
whereas the defect does not change; so it vanishes.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra GradedCompletion

variable {R : Type*} [Field R] [CharZero R] {ι : Type*} [DecidableEq ι]
  {a : CompletedChordAlgebra R (Fin 2)}

omit [CharZero R] in
/-- The chord on two strands doubles to the sum of its two copies. -/
theorem pull_chord_double :
    ChordAlgebra.pull R ![some 0, some 1, some 1] (ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1)) =
      ChordAlgebra.pull R ![some 0, some 1, none]
          (ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1)) +
        ChordAlgebra.pull R ![some 0, none, some 1]
          (ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1)) := by
  rw [ChordAlgebra.pull_of, ChordAlgebra.pull_of, ChordAlgebra.pull_of,
    show Diagram.lifts ![some 0, some 1, some 1] (Diagram.chord (0 : Fin 2) 1) =
      {Diagram.chord (0 : Fin 3) 1, Diagram.chord 0 2} by decide,
    show Diagram.lifts ![some 0, some 1, none] (Diagram.chord (0 : Fin 2) 1) =
      {Diagram.chord (0 : Fin 3) 1} by decide,
    show Diagram.lifts ![some 0, none, some 1] (Diagram.chord (0 : Fin 2) 1) =
      {Diagram.chord (0 : Fin 3) 2} by decide]
  simp

omit [CharZero R] in
/-- An element whose image under the substitution has no terms below degree `n` has none
either. -/
theorem mem_degreeGE_of_subst_mem (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    {n : ℕ} {x : CompletedChordAlgebra R ι}
    (hx : subst h x ∈ degreeGE (ChordAlgebra.degreePart R ι) n) :
    x ∈ degreeGE (ChordAlgebra.degreePart R ι) n := by
  suffices key : ∀ m ≤ n, x ∈ degreeGE (ChordAlgebra.degreePart R ι) m from key n le_rfl
  intro m
  induction m with
  | zero => intro _; rw [degreeGE_zero]; exact Submodule.mem_top
  | succ m ih =>
    intro hm
    have e := subst_sub_mem_degreeGE h h1 (ih (Nat.le_of_succ_le hm))
    have e' := Submodule.sub_mem _ (degreeGE_antitone _ hm hx) e
    rwa [sub_sub_cancel] at e'

omit [CharZero R] in
/-- The first term of an element is kept by the substitution. -/
theorem component_subst_of_mem_degreeGE (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    {n : ℕ} {x : CompletedChordAlgebra R ι} (hx : x ∈ degreeGE (ChordAlgebra.degreePart R ι) n) :
    component (ChordAlgebra.degreePart R ι) n (subst h x) =
      component (ChordAlgebra.degreePart R ι) n x :=
  component_eq_of_sub_mem_degreeGE (subst_sub_mem_degreeGE h h1 hx) (Nat.lt_succ_self n)

/-- The substitution sends `R_ij` to the exponential of half the copy of the element put in the
place of the chord. -/
theorem subst_rMatrix [Fintype ι] (h : IsChordValue a) {i j : ι} (hij : i ≠ j) :
    subst h (rMatrix R i j).val =
      GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn i j) a) := by
  show (subst h).toLinearMap (GradedCompletion.exp (halfChord R i j)) = _
  rw [map_exp_of_filtered (map_one (subst h)) (map_mul (subst h))
    (fun _ _ => subst_mem_degreeGE h) (component_zero_halfChord R i j)]
  unfold halfChord
  rw [AlgHom.toLinearMap_apply, map_smul, subst_chord_of_ne h hij]

omit [CharZero R] in
/-- The pair of the two strands is the identity. -/
theorem pull_pairOn_zero_one (x : CompletedChordAlgebra R (Fin 2)) :
    pull R (pairOn (0 : Fin 2) 1) x = x := by
  rw [show pairOn (0 : Fin 2) 1 = some from funext (by decide), pull_some]

variable {Φ Φ₀ : CompletedChordAlgebra R (Fin 3)}

omit [CharZero R] in
/-- When `φ` changes sign under the exchange of the first and the last strand, the linear term of
the hexagon expression changes sign under the exchange of the last two strands. -/
theorem pull_swap_linearised_hexagon {φ : ChordAlgebra R (Fin 3)}
    (hφ : φ + ChordAlgebra.pull R (fun i => some ((Equiv.swap (0 : Fin 3) 2).symm i)) φ = 0) :
    ChordAlgebra.pull R ![some 0, some 2, some 1]
        (ChordAlgebra.pull R (fun i => some ((finRotate 3).symm i)) φ + φ -
          ChordAlgebra.pull R (fun i => some ((Equiv.swap (0 : Fin 3) 1).symm i)) φ) =
      -(ChordAlgebra.pull R (fun i => some ((finRotate 3).symm i)) φ + φ -
          ChordAlgebra.pull R (fun i => some ((Equiv.swap (0 : Fin 3) 1).symm i)) φ) := by
  have hperm : ∀ (f f' : Fin 3 → Option (Fin 3)),
      (fun i => (![some 0, some 2, some 1] i).bind f) = f' →
      ChordAlgebra.pull R ![some 0, some 2, some 1] (ChordAlgebra.pull R f φ) =
        ChordAlgebra.pull R f' φ := fun f f' e => by rw [ChordAlgebra.pull_pull, e]
  have hsk : ∀ (f f' : Fin 3 → Option (Fin 3)),
      (fun i => (f i).bind fun j => some ((Equiv.swap (0 : Fin 3) 2).symm j)) = f' →
      ChordAlgebra.pull R f' φ = -ChordAlgebra.pull R f φ := fun f f' e => by
    have e' := congrArg (ChordAlgebra.pull R f) hφ
    rw [map_add, map_zero, ChordAlgebra.pull_pull, e] at e'
    exact eq_neg_of_add_eq_zero_right e'
  rw [map_sub, map_add,
    hperm _ (fun i => some ((Equiv.swap (0 : Fin 3) 2).symm i)) (funext (by decide)),
    hperm _ ![some 1, some 2, some 0] (funext (by decide)),
    eq_neg_of_add_eq_zero_right hφ,
    hsk (fun i => some ((Equiv.swap (0 : Fin 3) 1).symm i)) ![some 1, some 2, some 0]
      (funext (by decide)),
    hsk (fun i => some ((finRotate 3).symm i)) ![some 0, some 2, some 1] (funext (by decide))]
  abel

/-- The hexagon expression of an element with the crossing `exp (a / 2)`. -/
theorem subst_hexagon (h : IsChordValue a) (Ψ : CompletedChordAlgebra R (Fin 3)) :
    subst h (permute R (finRotate 3) Ψ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Ψ -
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
          (rMatrix R (0 : Fin 3) 1).val) =
      permute R (finRotate 3) (subst h Ψ) *
          double R 1 (GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • a)) * subst h Ψ -
        GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 2) a) *
          permute R (Equiv.swap 0 1) (subst h Ψ) *
          GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 1) a) := by
  have e1 : ∀ σ : Equiv.Perm (Fin 3), permute R σ (subst h Ψ) = subst h (permute R σ Ψ) :=
    fun σ => pull_subst h _ Ψ
  have e2 : subst h (double R 1 (rMatrix R (0 : Fin 2) 1).val) =
      double R 1 (subst h (rMatrix R (0 : Fin 2) 1).val) := (pull_subst h _ _).symm
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, e2, subst_rMatrix h (by decide),
    subst_rMatrix h (by decide), subst_rMatrix h (by decide), pull_pairOn_zero_one, e1, e1]

/-- The axioms that do not involve the crossing are carried back by the substitution, and the
hexagon as far as the crossings agree. -/
theorem isAssociatorBelow_of_subst (h : IsChordValue a)
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    {Ψ : CompletedChordAlgebra R (Fin 3)} (hΨ : subst h Ψ = Φ)
    (hd : ∀ i : Fin 3, delete R i Φ = 1) (hs : Φ * permute R (Equiv.swap 0 2) Φ = 1)
    (hs' : permute R (Equiv.swap 0 2) Φ * Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    {n : ℕ}
    (hh : permute R (finRotate 3) Φ *
          double R 1 (GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • a)) * Φ -
        GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 2) a) *
          permute R (Equiv.swap 0 1) Φ *
          GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 1) a) ∈
      degreeGE (ChordAlgebra.degreePart R (Fin 3)) n) :
    IsAssociatorBelow R n Ψ := by
  have zero : ∀ {m : ℕ} {x y : CompletedChordAlgebra R (Fin m)}, subst h x = subst h y →
      x - y ∈ degreeGE (ChordAlgebra.degreePart R (Fin m)) n := fun e => by
    rw [(subst_bijective h h1).1 e, sub_self]
    exact Submodule.zero_mem _
  have del : ∀ i : Fin 3, delete R i Ψ - 1 ∈ degreeGE (ChordAlgebra.degreePart R (Fin 2)) n :=
    fun i => zero (by rw [map_one, ← hd i, ← hΨ]; exact (pull_subst h _ Ψ).symm)
  have ep : ∀ {m : ℕ} (f : Fin m → Option (Fin 3)), subst h (pull R f Ψ) = pull R f Φ :=
    fun f => by rw [← pull_subst h f, hΨ]
  have ew : ∀ σ : Equiv.Perm (Fin 3), subst h (permute R σ Ψ) = permute R σ Φ := fun σ => ep _
  have ed : ∀ i : Fin 3, subst h (double R i Ψ) = double R i Φ := fun i => ep _
  have ea : ∀ i : Fin 4, subst h (addStrand R i Ψ) = addStrand R i Φ := fun i => ep _
  exact
    { delete_zero := del 0
      delete_one := del 1
      delete_two := del 2
      mul_permute := zero (by rw [map_mul, ew, hΨ, hs, map_one])
      permute_mul := zero (by rw [map_mul, ew, hΨ, hs', map_one])
      pentagon := zero (by rw [map_mul, map_mul, map_mul, ea, ea, ed, ed, ed, hp])
      hexagon := mem_degreeGE_of_subst_mem h h1 (by rw [subst_hexagon, hΨ]; exact hh) }

/-- **Additivity of the crossing, one degree.**  If the element is additive under doubling below
degree `n`, it is so in degree `n`. -/
theorem component_double_eq_of_below
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    (h0 : component (ChordAlgebra.degreePart R (Fin 2)) 0 a = 0)
    (hsym : pull R ![some 1, some 0] a = a) (hΦ₀ : IsAssociator R Φ₀)
    (hd : ∀ i : Fin 3, delete R i Φ = 1) (hs : Φ * permute R (Equiv.swap 0 2) Φ = 1)
    (hs' : permute R (Equiv.swap 0 2) Φ * Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (hh : permute R (finRotate 3) Φ *
          double R 1 (GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • a)) * Φ =
        GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 2) a) *
          permute R (Equiv.swap 0 1) Φ *
          GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 1) a))
    {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ d < n, component (ChordAlgebra.degreePart R (Fin 3)) d
        (pull R ![some 0, some 1, some 1] a) = component (ChordAlgebra.degreePart R (Fin 3)) d
        (pull R ![some 0, some 1, none] a + pull R ![some 0, none, some 1] a)) :
    component (ChordAlgebra.degreePart R (Fin 3)) n (pull R ![some 0, some 1, some 1] a) =
      component (ChordAlgebra.degreePart R (Fin 3)) n
        (pull R ![some 0, some 1, none] a + pull R ![some 0, none, some 1] a) := by
  obtain ⟨b, hb⟩ : ∃ b : CompletedChordAlgebra R (Fin 2),
      ∀ d, component (ChordAlgebra.degreePart R (Fin 2)) d b =
        if d < n then component (ChordAlgebra.degreePart R (Fin 2)) d a else 0 := by
    refine ⟨GradedCompletion.mk _ fun d => if d < n then ⟨_, component_mem d a⟩ else 0, fun d => ?_⟩
    rw [GradedCompletion.component_mk]
    split_ifs <;> rfl
  have hcv : IsChordValue b :=
    { component_zero := by rw [hb, if_pos (by omega), h0]
      symm := GradedCompletion.ext fun d => by
        rw [component_pull, hb]
        split_ifs
        · rw [← component_pull, hsym]
        · exact map_zero _
      double := GradedCompletion.ext fun d => by
        rw [map_add, component_pull, component_pull, component_pull, hb]
        split_ifs with hdn
        · rw [← component_pull, ← component_pull, ← component_pull, ih d hdn, map_add]
        · simp }
  have hb1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 b =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1) := by rw [hb, if_pos (by omega), h1]
  obtain ⟨Ψ, hΨ⟩ := (subst_bijective (ι := Fin 3) hcv hb1).2 Φ
  have hab : b - a ∈ degreeGE (ChordAlgebra.degreePart R (Fin 2)) n :=
    mem_degreeGE.mpr fun d hdn => by rw [map_sub, hb, if_pos hdn, sub_self]
  -- the crossings of `a` and of `b`, compared
  set c : R := algebraMap ℚ R 2⁻¹ with hc
  have hpos : ∀ {x : CompletedChordAlgebra R (Fin 2)},
      component (ChordAlgebra.degreePart R (Fin 2)) 0 x = 0 → ∀ (f : Fin 3 → Option (Fin 2)),
        c • pull R f x ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) 1 := fun {x} hx f =>
    mem_degreeGE.mpr fun d hd' => by
      obtain rfl : d = 0 := by omega
      rw [map_smul, component_pull, hx, map_zero, smul_zero]
  have hdiff : ∀ f : Fin 3 → Option (Fin 2),
      c • pull R f b - c • pull R f a ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := fun f => by
    rw [← smul_sub, ← map_sub]
    exact Submodule.smul_mem _ _ (pull_mem_degreeGE R f hab)
  have hexp : ∀ f : Fin 3 → Option (Fin 2),
      GradedCompletion.exp (c • pull R f b) - GradedCompletion.exp (c • pull R f a) ∈
        degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := fun f =>
    exp_sub_exp_mem_degreeGE (hpos hcv.component_zero f) (hpos h0 f) (hdiff f)
  have hexpc : ∀ f : Fin 3 → Option (Fin 2),
      component (ChordAlgebra.degreePart R (Fin 3)) n
          (GradedCompletion.exp (c • pull R f b) - GradedCompletion.exp (c • pull R f a)) =
        -(c • component (ChordAlgebra.degreePart R (Fin 3)) n (pull R f a)) := fun f => by
    rw [map_sub, component_exp_sub_component_exp (hpos hcv.component_zero f) (hpos h0 f) (hdiff f),
      map_smul, map_smul, component_pull R f n b, hb, if_neg (lt_irrefl n), map_zero, smul_zero,
      zero_sub]
  have hd2 : ∀ x : CompletedChordAlgebra R (Fin 2), double R 1 (GradedCompletion.exp (c • x)) =
      GradedCompletion.exp (c • pull R ![some 0, some 1, some 1] x) := fun x => by
    unfold double
    rw [show (fun j : Fin 3 => some ((1 : Fin 2).predAbove j)) =
      ![some 0, some 1, some 1] from funext (by decide)]
    show GradedCompletion.map _ _ _ = _
    rw [GradedCompletion.map_exp, ← map_smul]
    rfl
  have hp01 : pairOn (0 : Fin 3) 1 = ![some 0, some 1, none] := funext (by decide)
  have hp02 : pairOn (0 : Fin 3) 2 = ![some 0, none, some 1] := funext (by decide)
  -- the hexagon of the preimage
  have hΦ0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 := by
    refine component_zero_eq_one_of_component_zero_pull R
      (fun i : Fin 2 => some ((0 : Fin 3).succAbove i)) ?_
    show component _ 0 (delete R 0 Φ) = 1
    rw [hd, component_zero_one]
  have he0 : ∀ (x : CompletedChordAlgebra R (Fin 3)),
      component (ChordAlgebra.degreePart R (Fin 3)) 0 (GradedCompletion.exp x) = 1 :=
    fun x => GradedCompletion.component_zero_exp x
  have hw0 : ∀ σ : Equiv.Perm (Fin 3),
      component (ChordAlgebra.degreePart R (Fin 3)) 0 (permute R σ Φ) = 1 := fun σ =>
    component_zero_pull_eq_one R _ hΦ0
  set X := permute R (finRotate 3) Φ
  set Z := permute R (Equiv.swap 0 1) Φ
  have hdef : subst hcv (permute R (finRotate 3) Ψ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Ψ -
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
          (rMatrix R (0 : Fin 3) 1).val) =
      (X * GradedCompletion.exp (c • pull R ![some 0, some 1, some 1] b) * Φ -
        X * GradedCompletion.exp (c • pull R ![some 0, some 1, some 1] a) * Φ) -
      (GradedCompletion.exp (c • pull R ![some 0, none, some 1] b) * Z *
          GradedCompletion.exp (c • pull R ![some 0, some 1, none] b) -
        GradedCompletion.exp (c • pull R ![some 0, none, some 1] a) * Z *
          GradedCompletion.exp (c • pull R ![some 0, some 1, none] a)) := by
    rw [subst_hexagon, hΨ, hd2, hp01, hp02]
    rw [hd2, hp01, hp02] at hh
    rw [hh]
    abel
  have hzero : ∀ {x : CompletedChordAlgebra R (Fin 3)},
      x - x ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := fun {x} => by
    rw [sub_self]; exact Submodule.zero_mem _
  have hmem : subst hcv (permute R (finRotate 3) Ψ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Ψ -
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
          (rMatrix R (0 : Fin 3) 1).val) ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
    rw [hdef]
    exact Submodule.sub_mem _
      (mul_sub_mul_mem_degreeGE_of_sub_mem
        (mul_sub_mul_mem_degreeGE_of_sub_mem hzero (hexp _)) hzero)
      (mul_sub_mul_mem_degreeGE_of_sub_mem
        (mul_sub_mul_mem_degreeGE_of_sub_mem (hexp _) hzero) (hexp _))
  set g : ChordAlgebra R (Fin 3) := component (ChordAlgebra.degreePart R (Fin 3)) n
      (pull R ![some 0, some 1, some 1] a) -
    component (ChordAlgebra.degreePart R (Fin 3)) n
      (pull R ![some 0, some 1, none] a + pull R ![some 0, none, some 1] a) with hg
  have hval : component (ChordAlgebra.degreePart R (Fin 3)) n
      (permute R (finRotate 3) Ψ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Ψ -
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
          (rMatrix R (0 : Fin 3) 1).val) = -(c • g) := by
    rw [← component_subst_of_mem_degreeGE hcv hb1 (mem_degreeGE_of_subst_mem hcv hb1 hmem), hdef,
      map_sub, component_mul_mul_sub_mul_mul_of_sub_mem hzero (hexp _) hzero (hw0 _) (he0 _)
        (he0 _) hΦ0,
      component_mul_mul_sub_mul_mul_of_sub_mem (hexp _) hzero (hexp _) (he0 _) (hw0 _) (hw0 _)
        (he0 _), hexpc, hexpc, hexpc]
    simp only [sub_self, map_zero, add_zero, zero_add, hg, map_add, smul_sub, smul_add]
    abel
  have hbelow : IsAssociatorBelow R n Ψ := isAssociatorBelow_of_subst hcv hb1 hΨ hd hs hs' hp (by
    rw [← hΨ, ← subst_hexagon]; exact hmem)
  obtain ⟨F, hF1, hF2, hF3, hF⟩ := exists_symmetric_twist_below R hΦ₀ n hbelow
  have hA : IsAssociator R (twist R F Φ₀) :=
    isAssociator_twist R hΦ₀ F hF1 ⟨1, by rw [hF2, map_one]⟩ ⟨1, by rw [hF3, map_one]⟩
  set φ := component (ChordAlgebra.degreePart R (Fin 3)) n (Ψ - twist R F Φ₀) with hφ
  have hΨ0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Ψ = 1 :=
    hbelow.component_zero R (by omega)
  have hA0 := hA.component_zero R
  have hd3 : ∀ σ : Equiv.Perm (Fin 3), permute R σ Ψ - permute R σ (twist R F Φ₀) ∈
      degreeGE (ChordAlgebra.degreePart R (Fin 3)) n :=
    fun σ => pull_sub_pull_mem_degreeGE R _ hF
  have hz3 : ∀ (σ : Equiv.Perm (Fin 3)) {x : CompletedChordAlgebra R (Fin 3)},
      component (ChordAlgebra.degreePart R (Fin 3)) 0 x = 1 →
        component (ChordAlgebra.degreePart R (Fin 3)) 0 (permute R σ x) = 1 :=
    fun σ _ hx => component_zero_pull_eq_one R _ hx
  have hc3 : ∀ σ : Equiv.Perm (Fin 3), component (ChordAlgebra.degreePart R (Fin 3)) n
      (permute R σ Ψ - permute R σ (twist R F Φ₀)) =
        ChordAlgebra.pull R (fun i => some (σ.symm i)) φ := fun σ =>
    component_pull_sub_pull R _ n _ _
  -- skew symmetry
  have hskew : φ + ChordAlgebra.pull R (fun i => some ((Equiv.swap (0 : Fin 3) 2).symm i)) φ = 0 := by
    rw [← hc3, hφ, ← component_mul_sub_mul_of_sub_mem hF (hd3 _) hA0 (hz3 _ hΨ0),
      hA.mul_permute]
    have e : Ψ * permute R (Equiv.swap 0 2) Ψ = 1 :=
      (subst_bijective hcv hb1).1 (by
        rw [map_mul, map_one, hΨ]
        exact (congrArg (Φ * ·) ((pull_subst hcv _ Ψ).symm.trans (congrArg _ hΨ))).trans hs)
    rw [e, sub_self, map_zero]
  -- the hexagon in degree `n`
  have hhex : ChordAlgebra.pull R (fun i => some ((finRotate 3).symm i)) φ + φ -
      ChordAlgebra.pull R (fun i => some ((Equiv.swap (0 : Fin 3) 1).symm i)) φ = -(c • g) := by
    rw [← hval, ← hc3, ← hc3, hφ]
    have e : permute R (finRotate 3) (twist R F Φ₀) * double R 1 (rMatrix R (0 : Fin 2) 1).val *
          twist R F Φ₀ - (rMatrix R (0 : Fin 3) 2).val *
            permute R (Equiv.swap 0 1) (twist R F Φ₀) * (rMatrix R (0 : Fin 3) 1).val = 0 :=
      sub_eq_zero.mpr hA.hexagon
    conv_rhs => rw [← sub_zero (permute R (finRotate 3) Ψ * _ * Ψ - _), ← e, sub_sub_sub_comm,
      map_sub]
    rw [component_mul_mul_sub_mul_mul_of_sub_mem (x := permute R (finRotate 3) (twist R F Φ₀))
        (hd3 _) hzero hF (hz3 _ hA0) ?_ ?_ hΨ0,
      component_mul_mul_sub_mul_mul_of_sub_mem hzero (hd3 _) hzero ?_
        (hz3 _ hA0) (hz3 _ hΨ0) ?_]
    simp only [sub_self, map_zero, add_zero, zero_add]
    all_goals first
      | exact component_zero_rMatrix R _ _
      | exact component_zero_pull_eq_one R _ (component_zero_rMatrix R _ _)
  have hL := congrArg (ChordAlgebra.pull R ![some 0, some 2, some 1]) hhex
  rw [pull_swap_linearised_hexagon hskew] at hL
  have hgfix : ChordAlgebra.pull R ![some 0, some 2, some 1] g = g := by
    have e1 : (fun i => (![some 0, some 2, some 1] i : Option (Fin 3)).bind
        (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = ![some 0, some 1, some 1] :=
      funext (by decide)
    have e2 : (fun i => (![some 0, some 2, some 1] i : Option (Fin 3)).bind
        (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = ![some 0, none, some 1] :=
      funext (by decide)
    have e3 : (fun i => (![some 0, some 2, some 1] i : Option (Fin 3)).bind
        (![some 0, none, some 1] : Fin 3 → Option (Fin 2))) = ![some 0, some 1, none] :=
      funext (by decide)
    rw [hg, map_sub, map_add, map_add, component_pull, component_pull, component_pull,
      ChordAlgebra.pull_pull, ChordAlgebra.pull_pull, ChordAlgebra.pull_pull, e1, e2, e3,
      add_comm (ChordAlgebra.pull R ![some 0, none, some 1] _)]
  rw [map_neg, map_smul, hgfix, hhex] at hL
  have hL' : (2 : R) • -(c • g) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hL]
    exact neg_add_cancel _
  have hc0 : c ≠ 0 := by rw [hc]; simp
  rw [smul_neg, neg_eq_zero, smul_eq_zero_iff_right (two_ne_zero), smul_eq_zero_iff_right hc0,
    hg, sub_eq_zero] at hL'
  exact hL'

/-- **Functor-like data comes from an associator.**  A symmetric element on two strands with the
chord as first term and an element on three strands with the four axioms, the crossing being the
exponential of half the first, are the images of the chord and of an associator under the
substitution. -/
theorem exists_isAssociator_subst_eq
    (h1 : component (ChordAlgebra.degreePart R (Fin 2)) 1 a =
      ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1))
    (h0 : component (ChordAlgebra.degreePart R (Fin 2)) 0 a = 0)
    (hsym : pull R ![some 1, some 0] a = a) (hΦ₀ : IsAssociator R Φ₀)
    (hd : ∀ i : Fin 3, delete R i Φ = 1) (hs : Φ * permute R (Equiv.swap 0 2) Φ = 1)
    (hs' : permute R (Equiv.swap 0 2) Φ * Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (hh : permute R (finRotate 3) Φ *
          double R 1 (GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • a)) * Φ =
        GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 2) a) *
          permute R (Equiv.swap 0 1) Φ *
          GradedCompletion.exp (algebraMap ℚ R 2⁻¹ • pull R (pairOn 0 1) a)) :
    ∃ h : IsChordValue a, ∃ Ψ : CompletedChordAlgebra R (Fin 3),
      IsAssociator R Ψ ∧ subst h Ψ = Φ := by
  have key : ∀ n, component (ChordAlgebra.degreePart R (Fin 3)) n
      (pull R ![some 0, some 1, some 1] a) = component (ChordAlgebra.degreePart R (Fin 3)) n
        (pull R ![some 0, some 1, none] a + pull R ![some 0, none, some 1] a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp only [map_add, component_pull, h0, map_zero, add_zero]
      | 1, _ => rw [map_add, component_pull, component_pull, component_pull, h1, pull_chord_double]
      | m + 2, ih =>
        exact component_double_eq_of_below h1 h0 hsym hΦ₀ hd hs hs' hp hh (by omega) ih
  have h : IsChordValue a := ⟨h0, hsym, GradedCompletion.ext key⟩
  obtain ⟨Ψ, hΨ⟩ := (subst_bijective (ι := Fin 3) h h1).2 Φ
  refine ⟨h, Ψ, isAssociator_of_forall_isAssociatorBelow R fun n =>
    isAssociatorBelow_of_subst h h1 hΨ hd hs hs' hp ?_, hΨ⟩
  rw [sub_eq_zero.mpr hh]
  exact Submodule.zero_mem _

end StrandChord
