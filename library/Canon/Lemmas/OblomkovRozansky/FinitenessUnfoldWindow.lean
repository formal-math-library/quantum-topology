/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldBaseChange
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldChain
import Canon.Lemmas.OblomkovRozansky.FramedSpaces

/-!
# Windows of a chain space into configuration spaces

A chain `(X, Y, v), Y'`, `(g₁, Y₁), …, (g_l, Y_l)` has the frames `1, g₁, …, g_l, 1` with the
matrices `Y', Y₁, …, Y_l, Y`: the first and the last frame both move with the diagonal copy.  A
choice of some of these slots is a map to a configuration space along which every constant has a
lift fixed by `G` as soon as one of the chosen frames is `1`.  The windows of three neighbouring
slots ending at the last make a square with `π₁₃`.

## Main definitions

* `OblomkovRozansky.chainFrame n l`: the map to all slots.
* `OblomkovRozansky.closingWindow n l`: the last middle copy with the last slot.
* `OblomkovRozansky.triangleWindow n l`: the last two middle copies with the last slot.
* `OblomkovRozansky.chainSquare n l`: the square.

## Main results

* `OblomkovRozansky.exists_fixedLift`: lifts of constants fixed by `G`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n l m m' : ℕ}

/-- The configuration of the chosen copies. -/
def selectCopies (c : Fin m' → Fin m) :
    CopyMap (configurationSpace n m) (configurationSpace n m') where
  toFun z := ⟨z.X, z.g ∘ c, z.Y ∘ c, fun k => z.Y_strict (c k)⟩
  copies := c
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · exact X_mem_configRing q.1 q.2
      · exact g_mem_configRing (c q.1) q.2.1 q.2.2
      · exact detInv_mem_configRing (c k)
      · exact Y_mem_configRing (c q.1) q.2.1 q.2.2
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

/-- Where the frame `k` is `1`, every constant has a lift fixed by `G`. -/
theorem exists_fixedLiftAt (k : Fin m) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n m) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ f ∈ regularMaps (configurationSpace n m).ring W,
      (∀ g : GL (Fin n) ℂ, (configurationSpace n m).mapRep ρ (g, 1, 1) f = f) ∧
        ∀ x : ConfigPoint n m, x.g k = 1 → f x = w := by
  refine ⟨fun x : ConfigPoint n m => ρ (x.g k, 1, 1) w,
    comp_mem_regularMaps (fun x : ConfigPoint n m => ((x.g k, 1, 1) :
      EquivGroup (GL (Fin n) ℂ) n m)) (fun a ha => ?_) (hρ w),
    fun g => funext fun x => ?_, fun x hx => by
      show ρ (x.g k, 1, 1) w = w
      rw [hx, show ((1, 1, 1) : EquivGroup (GL (Fin n) ℂ) n m) = 1 from rfl, map_one]
      rfl⟩
  · show (fun x : ConfigPoint n m => a (x.g k, 1, 1)) ∈ configRing n m
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
      · induction hc using Algebra.adjoin_induction with
        | mem u hu =>
          rcases hu with ⟨p, rfl⟩ | rfl
          · exact g_mem_configRing k p.1 p.2
          · exact detInv_mem_configRing k
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
      · rcases hy with rfl | rfl | rfl | rfl <;> simp [← Pi.one_def]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · show ρ (g, 1, 1) (ρ ((((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n m)⁻¹ • x : ConfigPoint n m).g k,
      1, 1) w) = ρ (x.g k, 1, 1) w
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    refine Prod.ext ?_ (Prod.ext (funext fun _ => ?_) ?_)
    · show g * (g⁻¹ * x.g k * (1 : GL (Fin n) ℂ)⁻¹) = x.g k
      simp
    all_goals simp

/-- Along a map to configurations with one frame equal to `1`, every constant has a lift fixed by
`G`. -/
theorem exists_fixedLift {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {ℓ' : ℕ}
    {T : BorelSpace G' R₀' n ℓ'} (φ : CopyMap T (configurationSpace n m)) (k : Fin m)
    (hk : ∀ z, (φ.toFun z).g k = 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n m) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ f ∈ regularMaps (configurationSpace n m).ring W,
      (∀ g : GL (Fin n) ℂ, (configurationSpace n m).mapRep ρ (g, 1, 1) f = f) ∧
        ∀ z, f (φ.toFun z) = w := by
  obtain ⟨f, hf, hfix, hw⟩ := exists_fixedLiftAt k hρ w
  exact ⟨f, hf, hfix, fun z => hw _ (hk z)⟩

/-- All slots of a chain, as a configuration. -/
def chainConfig (z : ChainPoint n l) : ConfigPoint n (l + 2) where
  X := z.base.triple.X
  g := Fin.snoc (Fin.cons 1 fun k => (z.flag k).1.g 0) 1
  Y := Fin.snoc (Fin.cons z.base.Y' fun k => (z.flag k).1.Y 0) z.base.triple.Y
  Y_strict k i j h := by
    cases k using Fin.lastCases with
    | last => simpa using z.base.triple.strictlyUpper h
    | cast k =>
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.snoc_castSucc, Fin.cons_zero]
        exact z.base.Y'_strict i j h
      | succ k =>
        simp only [Fin.snoc_castSucc, Fin.cons_succ]
        exact (z.flag k).1.Y_strict 0 i j h

theorem chainConfig_g_last (z : ChainPoint n l) : (chainConfig z).g (Fin.last (l + 1)) = 1 :=
  Fin.snoc_last (α := fun _ => GL (Fin n) ℂ) _ _

theorem chainConfig_g_zero (z : ChainPoint n l) :
    (chainConfig z).g (0 : Fin (l + 1)).castSucc = 1 :=
  Fin.snoc_castSucc (α := fun _ => GL (Fin n) ℂ) 1
    (Fin.cons 1 fun k => (z.flag k).1.g 0) 0

theorem chainConfig_g_succ (z : ChainPoint n l) (k : Fin l) :
    (chainConfig z).g k.succ.castSucc = (z.flag k).1.g 0 :=
  Fin.snoc_castSucc (α := fun _ => GL (Fin n) ℂ) _ _ _

theorem chainConfig_Y_last (z : ChainPoint n l) :
    (chainConfig z).Y (Fin.last (l + 1)) = z.base.triple.Y :=
  Fin.snoc_last (α := fun _ => Matrix (Fin n) (Fin n) ℂ) _ _

theorem chainConfig_Y_zero (z : ChainPoint n l) :
    (chainConfig z).Y (0 : Fin (l + 1)).castSucc = z.base.Y' :=
  Fin.snoc_castSucc (α := fun _ => Matrix (Fin n) (Fin n) ℂ) z.base.triple.Y
    (Fin.cons z.base.Y' fun k => (z.flag k).1.Y 0) 0

theorem chainConfig_Y_succ (z : ChainPoint n l) (k : Fin l) :
    (chainConfig z).Y k.succ.castSucc = (z.flag k).1.Y 0 :=
  Fin.snoc_castSucc (α := fun _ => Matrix (Fin n) (Fin n) ℂ) _ _ _

/-- The copy that moves each slot. -/
def frameCopies (l : ℕ) : Fin (l + 2) → Fin (l + 1) :=
  Fin.snoc id 0

theorem frameCopies_last (l : ℕ) : frameCopies l (Fin.last (l + 1)) = 0 :=
  Fin.snoc_last (α := fun _ => Fin (l + 1)) _ _

theorem frameCopies_castSucc (l : ℕ) (k : Fin (l + 1)) : frameCopies l k.castSucc = k :=
  Fin.snoc_castSucc (α := fun _ => Fin (l + 1)) _ _ _

/-- The map to all slots. -/
def chainFrame (n l : ℕ) : CopyMap (chainSpace n l) (configurationSpace n (l + 2)) where
  toFun := chainConfig
  copies := frameCopies l
  groupPart := ((borelSubgroup n).subtype.comp (Pi.evalMonoidHom _ 0)).comp
    ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))
  groupPart_regular _ := copyZero_mem
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
      · exact base_mem_chainRing (triple_mem_restrictedRing (FreeTriple.entry 0 q.1 q.2).2)
      · cases k using Fin.lastCases with
        | last =>
          simp only [chainConfig_g_last]
          exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
        | cast k =>
          cases k using Fin.cases with
          | zero =>
            simp only [chainConfig_g_zero]
            exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
          | succ k =>
            simp only [chainConfig_g_succ]
            exact flag_mem_chainRing k (a := restrictFlag n fun z => (z.g 0).val i j)
              ⟨_, g_mem_configRing 0 i j, rfl⟩
      · cases k using Fin.lastCases with
        | last => simp [chainConfig_g_last, ← Pi.one_def]
        | cast k =>
          cases k using Fin.cases with
          | zero =>
            simp only [chainConfig_g_zero]
            exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
          | succ k =>
            simp only [chainConfig_g_succ]
            exact flag_mem_chainRing k (a := restrictFlag n fun z => ((z.g 0).val.det)⁻¹)
              ⟨_, detInv_mem_configRing 0, rfl⟩
      · cases k using Fin.lastCases with
        | last =>
          simp only [chainConfig_Y_last]
          exact base_mem_chainRing (triple_mem_restrictedRing (FreeTriple.entry 1 i j).2)
        | cast k =>
          cases k using Fin.cases with
          | zero =>
            simp only [chainConfig_Y_zero]
            exact base_mem_chainRing (Y'_mem_restrictedRing i j)
          | succ k =>
            simp only [chainConfig_Y_succ]
            exact flag_mem_chainRing k (a := restrictFlag n fun z => z.Y 0 i j)
              ⟨_, Y_mem_configRing 0 i j, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul h z := by
    have hc := closurePoint_smul (restrictHom Unit n (innerCopy 0) h) z.base
    refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
    · exact (congrArg ConfigPoint.X hc :)
    · show (chainConfig (h • z)).g k = (h.2.1 0 : GL (Fin n) ℂ) * (chainConfig z).g k *
        (h.2.1 (frameCopies l k) : GL (Fin n) ℂ)⁻¹
      cases k using Fin.lastCases with
      | last => simp [chainConfig_g_last, frameCopies_last]
      | cast k =>
        rw [frameCopies_castSucc]
        cases k using Fin.cases with
        | zero => rw [chainConfig_g_zero, chainConfig_g_zero, mul_one, mul_inv_cancel]
        | succ k =>
          rw [chainConfig_g_succ, chainConfig_g_succ]
          rfl
    · show (chainConfig (h • z)).Y k = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 (frameCopies l k) : GL (Fin n) ℂ).val * (chainConfig z).Y k *
          ((h.2.1 (frameCopies l k) : GL (Fin n) ℂ)⁻¹).val)
      cases k using Fin.lastCases with
      | last =>
        rw [chainConfig_Y_last, chainConfig_Y_last, frameCopies_last]
        exact congrFun (congrArg ConfigPoint.Y hc) 1
      | cast k =>
        rw [frameCopies_castSucc]
        cases k using Fin.cases with
        | zero =>
          rw [chainConfig_Y_zero, chainConfig_Y_zero]
          exact congrFun (congrArg ConfigPoint.Y hc) 0
        | succ k =>
          rw [chainConfig_Y_succ, chainConfig_Y_succ]
          rfl

/-- The chosen slots of a chain. -/
def chainWindow (c : Fin m → Fin (l + 2)) : CopyMap (chainSpace n l) (configurationSpace n m) :=
  (selectCopies c).comp (chainFrame n l)

/-- The last middle copy and the last slot. -/
def closingWindow (n l : ℕ) : CopyMap (chainSpace n l) (configurationSpace n 2) :=
  chainWindow ![(Fin.last l).castSucc, Fin.last (l + 1)]

/-- The last two middle copies and the last slot. -/
def triangleWindow (n l : ℕ) : CopyMap (chainSpace n (l + 1)) (configurationSpace n 3) :=
  chainWindow
    ![(Fin.last l).castSucc.castSucc, (Fin.last (l + 1)).castSucc, Fin.last (l + 2)]

theorem closingWindow_g_one (z : ChainPoint n l) : ((closingWindow n l).toFun z).g 1 = 1 := by
  show (chainConfig z).g (Fin.last (l + 1)) = 1
  simp [chainConfig_g_last]

theorem triangleWindow_g_two (z : ChainPoint n (l + 1)) :
    ((triangleWindow n l).toFun z).g 2 = 1 := by
  show (chainConfig z).g (Fin.last (l + 2)) = 1
  simp [chainConfig_g_last]

/-- With no middle copy the closing window is the map of the closure. -/
theorem closingWindow_zero (z : ChainPoint n 0) :
    (closingWindow n 0).toFun z = closurePoint z.base := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
    rfl

theorem chainConfig_castSucc (z : ChainPoint n (l + 1)) (k : Fin (l + 1)) :
    (chainConfig z).g k.castSucc.castSucc =
        (chainConfig (splitLast n l z).1).g k.castSucc ∧
      (chainConfig z).Y k.castSucc.castSucc =
        (chainConfig (splitLast n l z).1).Y k.castSucc := by
  cases k using Fin.cases with
  | zero =>
    exact ⟨(chainConfig_g_zero z).trans (chainConfig_g_zero _).symm,
      (chainConfig_Y_zero z).trans (chainConfig_Y_zero _).symm⟩
  | succ k =>
    have h : k.succ.castSucc.castSucc = k.castSucc.succ.castSucc := by rw [Fin.succ_castSucc]
    constructor <;> rw [h]
    · exact (chainConfig_g_succ z k.castSucc).trans
        (chainConfig_g_succ (splitLast n l z).1 k).symm
    · exact (chainConfig_Y_succ z k.castSucc).trans
        (chainConfig_Y_succ (splitLast n l z).1 k).symm

/-- The square of the projection that forgets the last middle copy and of `π₁₃`. -/
def chainSquare (n l : ℕ) : CopyBaseChange (chainProjection n l) (proj13 n) where
  base := closingWindow n l
  total := triangleWindow n l
  fibreMap := Equiv.refl _
  equiv_total z := by
    obtain ⟨hg, hY⟩ := chainConfig_castSucc z (Fin.last l)
    refine Prod.ext (ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_))
      (Subtype.ext (ConfigPoint.ext (z.flag (Fin.last l)).2.symm (funext fun k => ?_)
        (funext fun k => ?_)))
    · fin_cases k
      · exact hg
      · show (chainConfig z).g (Fin.last (l + 2)) =
          (chainConfig (splitLast n l z).1).g (Fin.last (l + 1))
        simp [chainConfig]
    · fin_cases k
      · exact hY
      · show (chainConfig z).Y (Fin.last (l + 2)) =
          (chainConfig (splitLast n l z).1).Y (Fin.last (l + 1))
        simp [chainConfig, splitLast]
    · show (chainConfig z).g (Fin.last (l + 1)).castSucc = (z.flag (Fin.last l)).1.g k
      rw [Subsingleton.elim k 0, ← Fin.succ_last]
      exact chainConfig_g_succ z _
    · show (chainConfig z).Y (Fin.last (l + 1)).castSucc = (z.flag (Fin.last l)).1.Y k
      rw [Subsingleton.elim k 0, ← Fin.succ_last]
      exact chainConfig_Y_succ z _
  copies_outer k := by
    fin_cases k
    · show frameCopies (l + 1) (Fin.last l).castSucc.castSucc =
        (Fin.last (l + 1)).succAbove (frameCopies l (Fin.last l).castSucc)
      simp [frameCopies]
    · show frameCopies (l + 1) (Fin.last (l + 2)) =
        (Fin.last (l + 1)).succAbove (frameCopies l (Fin.last (l + 1)))
      simp [frameCopies]
  copies_inner := by
    show frameCopies (l + 1) (Fin.last (l + 1)).castSucc = Fin.last (l + 1)
    simp [frameCopies]
  groupPart_restrict h := by
    show (h.2.1 0 : GL (Fin n) ℂ) = (h.2.1 ((Fin.last (l + 1)).succAbove 0) : GL (Fin n) ℂ)
    simp
  fibre_smul h (y : flagFibre n) := by
    show slotHom n (Fin.last (l + 1)) h • y =
      restrictHom (GL (Fin n) ℂ) n (innerCopy (1 : Fin 3)) ((triangleWindow n l).groupHom h) • y
    refine congrArg (· • y) (Prod.ext rfl (Prod.ext (funext fun _ => ?_) rfl))
    show h.2.1 (Fin.last (l + 1)) = h.2.1 (frameCopies (l + 1) (Fin.last (l + 1)).castSucc)
    simp [frameCopies]
  fibre_ring _ := Iff.rfl

end OblomkovRozansky
