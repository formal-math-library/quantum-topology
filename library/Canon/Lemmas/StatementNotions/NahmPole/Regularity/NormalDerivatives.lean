/-
Conormality from bounds along the boundary and an equation for the normal derivative.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.PoleRegularity

/-!
# Normal derivatives by induction

A function is conormal of order `a` when all its derivatives along the boundary are `O(y ^ a)` and
`y ∂_y` of it has at most as many normal derivatives bounded as it has itself.  No linearity of the
equation is used: the classes are closed under bilinear operations.

## Main definitions

* `KapustinWitten.IsTangentialUpTo n a W f`: each derivative along the boundary is conormal of
  order `a` up to `n` derivatives.

## Main results

* `KapustinWitten.isConormal_of_normal_step`: the induction.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n : ℕ} {a b : ℝ} {W : Set Coord} {f g : Coord → E}

/-- `y ∂_y` commutes with the derivatives along the boundary. -/
theorem conormalDeriv_normal_comm {O : Set Coord} (hO : IsOpen O)
    (hf : ∀ z ∈ O, ContDiffAt ℝ ∞ f z) (l : List (Fin 3)) :
    EqOn (conormalDeriv [3] (conormalDeriv (l.map Fin.castSucc) f))
      (conormalDeriv (l.map Fin.castSucc) (conormalDeriv [3] f)) O := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons j l ih =>
    intro z hz
    set p := conormalDeriv (l.map Fin.castSucc) f
    have hp : ∀ w ∈ O, ContDiffAt ℝ ∞ p w := fun w hw => contDiffAt_conormalDeriv (hf w hw) _
    have h : fderiv ℝ (fun w : Coord => w 3 • fderiv ℝ p w (Pi.single 3 1)) z =
        fderiv ℝ (conormalDeriv (l.map Fin.castSucc) (conormalDeriv [3] f)) z := by
      have := (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
      rw [show conormalDeriv [3] p = fun w : Coord => w 3 • fderiv ℝ p w (Pi.single 3 1) from
        funext fun w => by simp [conormalDeriv]] at this
      exact this
    have hj : (j.castSucc : Fin 4) ≠ 3 := (Fin.castSucc_lt_last j).ne
    have h1 : DifferentiableAt ℝ (fderiv ℝ p) z :=
      ((hp z hz).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ p w (Pi.single 3 1)) z :=
      h1.clm_apply (differentiableAt_const _)
    have hsym := (hp z hz).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact le_of_lt (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2)))
    rw [List.map_cons,
      show conormalDeriv (j.castSucc :: l.map Fin.castSucc) (conormalDeriv [3] f) z =
        fderiv ℝ (conormalDeriv (l.map Fin.castSucc) (conormalDeriv [3] f)) z
          (Pi.single j.castSucc 1) by simp [conormalDeriv, hj], ← h,
      fderiv_fun_smul (hasFDerivAt_apply (3 : Fin 4) z).differentiableAt h2]
    simp only [fderiv_clm_apply h1 (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add]
    simp [conormalDeriv, hj, p, (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ)
      (3 : Fin 4) z).fderiv, hsym.eq (Pi.single 3 1) (Pi.single j.castSucc 1),
      fderiv_clm_apply h1 (differentiableAt_const _)]

/-- Each derivative along the boundary is conormal of order `a` up to `n` derivatives. -/
def IsTangentialUpTo (n : ℕ) (a : ℝ) (W : Set Coord) (f : Coord → E) : Prop :=
  ∀ l : List (Fin 3), IsConormalUpTo n a W (conormalDeriv (l.map Fin.castSucc) f)

/-- A conormal function is in all the classes. -/
theorem IsConormal.isTangentialUpTo (h : IsConormal a W f) (n : ℕ) :
    IsTangentialUpTo n a W f := fun l => by
  induction l with
  | nil => exact h n
  | cons j l _ =>
    refine ⟨fun z hz => contDiffAt_conormalDeriv ((h 0).1 z hz) _, fun k hk K hK hKW => ?_⟩
    have happ : conormalDeriv k (conormalDeriv ((j :: l).map Fin.castSucc) f) =
        conormalDeriv (k ++ (j :: l).map Fin.castSucc) f := by
      clear hk
      induction k with
      | nil => rfl
      | cons μ k ih => simp only [List.cons_append, conormalDeriv, ih]
    rw [happ]
    exact (h _).2 _ le_rfl K hK hKW

namespace IsTangentialUpTo

/-- A smaller exponent. -/
theorem mono (h : IsTangentialUpTo n a W f) (hb : b ≤ a) : IsTangentialUpTo n b W f :=
  fun l => (h l).mono hb

/-- A function equal where `y > 0`. -/
theorem congr (hW : IsOpen W) (h : IsTangentialUpTo n a W f) (hfg : EqOn f g (W ∩ upperPart)) :
    IsTangentialUpTo n a W g :=
  fun l => (h l).congr hW (conormalDeriv_congr (hW.inter isOpen_upperPart) hfg _)

/-- A sum. -/
theorem add (hW : IsOpen W) (hf : IsTangentialUpTo n a W f) (hg : IsTangentialUpTo n a W g) :
    IsTangentialUpTo n a W fun z => f z + g z := fun l =>
  ((hf l).add hW (hg l)).congr hW
    (conormalDeriv_add (hW.inter isOpen_upperPart) (hf []).1 (hg []).1 _).symm

/-- A finite sum. -/
theorem sum (hW : IsOpen W) {κ : Type*} (s : Finset κ) {h : κ → Coord → E}
    (hh : ∀ k ∈ s, IsTangentialUpTo n a W (h k)) :
    IsTangentialUpTo n a W fun z => ∑ k ∈ s, h k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsConormal.zero (E := E) (a := a) (W := W)).isTangentialUpTo n
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hh k (Finset.mem_insert_self _ _)).add hW
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- A bounded linear image. -/
theorem clm (hW : IsOpen W) (hf : IsTangentialUpTo n a W f) (L : E →L[ℝ] F) :
    IsTangentialUpTo n a W fun z => L (f z) := fun l =>
  ((hf l).clm hW L).congr hW (conormalDeriv_clm (hW.inter isOpen_upperPart) (hf []).1 L _).symm

/-- A derivative along the boundary. -/
theorem deriv (hf : IsTangentialUpTo n a W f) (j : Fin 3) :
    IsTangentialUpTo n a W (conormalDeriv [j.castSucc] f) := fun l => by
  simpa only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append] using
    hf (l ++ [j])

/-- A bilinear image, for the derivatives along the boundary up to an order. -/
theorem bilinear_of_length (hW : IsOpen W) (B : E →L[ℝ] F →L[ℝ] H) {k : Coord → F} {m : ℕ}
    (hf : ∀ l : List (Fin 3), l.length ≤ m →
      IsConormalUpTo n a W (conormalDeriv (l.map Fin.castSucc) f))
    (hk : ∀ l : List (Fin 3), l.length ≤ m →
      IsConormalUpTo n b W (conormalDeriv (l.map Fin.castSucc) k)) :
    ∀ l : List (Fin 3), l.length ≤ m →
      IsConormalUpTo n (a + b) W (conormalDeriv (l.map Fin.castSucc) fun z => B (f z) (k z)) := by
  have hO := hW.inter isOpen_upperPart
  intro l hl
  induction l using List.reverseRecOn generalizing f k m with
  | nil => exact IsConormalUpTo.bilinear hW B (hf [] hl) (hk [] hl)
  | append_singleton l j ih =>
    rw [List.length_append, List.length_singleton] at hl
    have hf0 := hf [] (Nat.zero_le _)
    have hk0 := hk [] (Nat.zero_le _)
    have hf1 : ∀ l' : List (Fin 3), l'.length ≤ l.length →
        IsConormalUpTo n a W (conormalDeriv (l'.map Fin.castSucc)
          (conormalDeriv [j.castSucc] f)) := fun l' h => by
      simpa only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append] using
        hf (l' ++ [j]) (by simp; omega)
    have hk1 : ∀ l' : List (Fin 3), l'.length ≤ l.length →
        IsConormalUpTo n b W (conormalDeriv (l'.map Fin.castSucc)
          (conormalDeriv [j.castSucc] k)) := fun l' h => by
      simpa only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append] using
        hk (l' ++ [j]) (by simp; omega)
    have he : EqOn (conormalDeriv [j.castSucc] fun z => B (f z) (k z))
        (fun z => B (conormalDeriv [j.castSucc] f z) (k z) +
          B (f z) (conormalDeriv [j.castSucc] k z)) (W ∩ upperPart) := fun z hz => by
      have hB := B.hasFDerivAt_of_bilinear
        ((hf0.1 z hz).differentiableAt (by simp)).hasFDerivAt
        ((hk0.1 z hz).differentiableAt (by simp)).hasFDerivAt
      simp only [List.map_nil, conormalDeriv] at hB
      simp [conormalDeriv_castSucc, hB.fderiv, add_comm]
    have h1 := ih hf1 (fun l' h => hk l' (by omega)) le_rfl
    have h2 := ih (fun l' h => hf l' (by omega)) hk1 le_rfl
    refine (h1.add hW h2).congr hW fun z hz => ?_
    simp only [List.map_append, List.map_cons, List.map_nil, conormalDeriv_append]
    rw [conormalDeriv_congr hO he _ hz,
      conormalDeriv_add hO (fun w hw => ?_) (fun w hw => ?_) _ hz]
    · exact (B.contDiff.contDiffAt.comp w ((hf1 [] (Nat.zero_le _)).1 w hw)).clm_apply
        (hk0.1 w hw)
    · exact (B.contDiff.contDiffAt.comp w (hf0.1 w hw)).clm_apply
        ((hk1 [] (Nat.zero_le _)).1 w hw)

/-- A bilinear image: the exponents add. -/
theorem bilinear (hW : IsOpen W) (B : E →L[ℝ] F →L[ℝ] H) {k : Coord → F}
    (hf : IsTangentialUpTo n a W f) (hk : IsTangentialUpTo n b W k) :
    IsTangentialUpTo n (a + b) W fun z => B (f z) (k z) := fun l =>
  bilinear_of_length hW B (fun l' _ => hf l') (fun l' _ => hk l') l le_rfl

/-- A power of `y` raises the exponent. -/
theorem height_smul (hW : IsOpen W) (hf : IsTangentialUpTo n a W f) :
    IsTangentialUpTo n (1 + a) W fun z => z 3 • f z :=
  (((isConormal_rpow hW (1 : ℝ)).isTangentialUpTo n).bilinear hW
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hf).congr hW fun z _ => by simp

end IsTangentialUpTo

/-- **The induction on normal derivatives.**  If all derivatives along the boundary are `O(y ^ a)`
and `y ∂_y f` has the bounds up to `n` derivatives whenever `f` has them, `f` is conormal of order
`a`. -/
theorem isConormal_of_normal_step (hW : IsOpen W) (h0 : IsTangentialUpTo 0 a W f)
    (hstep : ∀ n, IsTangentialUpTo n a W f → IsTangentialUpTo n a W (conormalDeriv [3] f)) :
    IsConormal a W f := by
  suffices h : ∀ n, IsTangentialUpTo n a W f from fun n => h n []
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine fun l => isConormalUpTo_succ.2 ⟨h0 l, fun μ => ?_⟩
    induction μ using Fin.lastCases with
    | last =>
      exact (hstep n ih l).congr hW
        (conormalDeriv_normal_comm (hW.inter isOpen_upperPart) (h0 []).1 l).symm
    | cast j =>
      refine (ih (j :: l)).congr hW fun z _ => ?_
      simp [conormalDeriv]

end KapustinWitten
