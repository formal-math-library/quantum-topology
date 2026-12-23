import Canon.Lemmas.Tangle.Ribbon.Stacking
import Canon.Lemmas.Tangle.Ribbon.StackingRelations
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Lemmas.Tangle.StrandTurns
import Canon.Lemmas.Tangle.FramedTensorUnit

/-!
# The class of a block of curls

For stacking and juxtaposition of classes of framed tangles (`TangleB.FramedHom.Stacking`), the
class of the word `TangleB.twistSlabs n s L R` of `|n|` curls on a strand of sign `s`, between
the passive strands `L` and `R`, is the `n`-th power of the twist of the strand between the
passive strands (`TangleB.FramedHom.Stacking.wordClass_twistSlabs`), which is the class of the
vertical strands `L ++ s :: R` with `n` further full turns of the blackboard framing on the
strand that carries the curls (`TangleB.FramedHom.Stacking.isClassOf_tensor_twistArcs`).
-/

open Set CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace FramedHom

namespace Stacking

open RibbonCat

variable (G : Stacking)

/-- The class of the curl to the right of the strand of sign `s` is the class of every framed
vertical strand of the letter `s` whose framing makes one full turn: `TangleB.Curve.turningFrame 1`
when `p = s`, and `TangleB.Curve.turningFrame (-1)` otherwise. -/
theorem isClassOf_real_curlR (p s : Bool) {V : FramedTangleB 1 0}
    (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      V.arcFrame 0 t = TangleB.Curve.turningFrame (if p = s then 1 else -1) t) :
    (G.real (RibbonCat.curlR p s)).IsClassOf V := by
  have e : G.real (RibbonCat.curlR p s) = G.eval (Diag.curlR p s) := rfl
  rw [e, G.eval_curlR]
  exact isClassOf_curlR (fun f g h => (G.isComp_iff f g h).1)
    (fun f g h => (G.isTensor_iff f g h).1) p s hV hF

/-- The class of the `n`-th power of the twist of the strand of sign `s` is the class of every
framed vertical strand of the letter `s` whose framing is the turning frame with `n` turns for
the strand directed downwards, and with `-n` turns for the strand directed upwards. -/
theorem isClassOf_real_twistAut_zpow (s : Bool) (n : ℤ) :
    ∀ {V : FramedTangleB 1 0}, V.toTangleB = TangleB.strands [s] →
      (∀ t ∈ Icc (0 : ℝ) 1,
        V.arcFrame 0 t = TangleB.Curve.turningFrame (if s then n else -n) t) →
      (G.real (twistAut s ^ n).hom).IsClassOf V := by
  have hc : ∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
      f.IsComp g h → h = G.comp f g := fun f g h => (G.isComp_iff f g h).1
  induction n using Int.induction_on with
  | zero =>
    intro V hV hF
    have e : G.real (twistAut s ^ (0 : ℤ)).hom = strands [s] := G.real_id _
    rw [e]
    have hb : V.IsBlackboard := ⟨fun i t ht => by
      rw [Subsingleton.elim i 0, hF t ht]
      cases s <;> simp [TangleB.Curve.turningFrame_zero_turns], fun j => j.elim0⟩
    exact (isClassOf_mk _ _).of_freeEndIsotopic
      (FramedTangleB.isReparam_of_isBlackboard ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ hb
        (hV ▸ TangleB.IsReparam.refl _)).fixedEndIsotopic.isotopic.freeEndIsotopic
  | succ i ih =>
    intro V hV hF
    obtain ⟨Y₁, h₁, hF₁⟩ := FramedTangleB.exists_turningFrame s (if s then (i : ℤ) else -(i : ℤ))
    obtain ⟨Y₂, h₂, hF₂⟩ := FramedTangleB.exists_turningFrame s (if true = s then 1 else -1)
    have e : G.real (twistAut s ^ ((i : ℤ) + 1)).hom =
        G.comp (G.real (RibbonCat.curlR true s)) (G.real (twistAut s ^ (i : ℤ)).hom) := by
      rw [zpow_add_one]
      exact G.real_comp _ _
    rw [e]
    have hk : (if s then ((i : ℤ) + 1) else -((i : ℤ) + 1)) =
        (if s then (i : ℤ) else -(i : ℤ)) + (if true = s then 1 else -1) := by
      cases s
      · simp only [Bool.false_eq_true, if_false, Bool.true_eq_false]
        ring
      · simp only [if_true]
    exact isClassOf_comp_turningFrame hc s _ _ h₁ hF₁ h₂ hF₂ hV (fun t ht => by rw [hF t ht, hk])
      (G.isClassOf_real_curlR true s h₂ hF₂) (ih h₁ hF₁)
  | pred i ih =>
    intro V hV hF
    obtain ⟨Y₁, h₁, hF₁⟩ :=
      FramedTangleB.exists_turningFrame s (if s then -(i : ℤ) else -(-(i : ℤ)))
    obtain ⟨Y₂, h₂, hF₂⟩ := FramedTangleB.exists_turningFrame s (if false = s then 1 else -1)
    have e : G.real (twistAut s ^ (-(i : ℤ) - 1)).hom =
        G.comp (G.real (RibbonCat.curlR false s)) (G.real (twistAut s ^ (-(i : ℤ))).hom) := by
      rw [zpow_sub_one]
      exact G.real_comp _ _
    rw [e]
    have hk : (if s then (-(i : ℤ) - 1) else -(-(i : ℤ) - 1)) =
        (if s then -(i : ℤ) else -(-(i : ℤ))) + (if false = s then 1 else -1) := by
      cases s
      · simp only [Bool.false_eq_true, if_false, if_true]
        ring
      · simp only [if_true, Bool.false_eq_true, if_false]
        ring
    exact isClassOf_comp_turningFrame hc s _ _ h₁ hF₁ h₂ hF₂ hV (fun t ht => by rw [hF t ht, hk])
      (G.isClassOf_real_curlR false s h₂ hF₂) (ih h₁ hF₁)

/-- The tensor product of the classes of two framed tangles is the class of every tensor
product of the two. -/
theorem isClassOf_tensor {u v w z : List Bool} {a₁ c₁ a₂ c₂ a c : ℕ} {f : FramedHom u v}
    {g : FramedHom w z} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hf : f.IsClassOf S) (hg : g.IsClassOf T) (h : S.IsTensor T U) :
    (G.tensor f g).IsClassOf U := by
  obtain ⟨hS, rfl⟩ := hf
  obtain ⟨hT, rfl⟩ := hg
  have hU := FramedTangleB.IsTensor.hasEnds h hS hT
  rw [← (G.isTensor_iff _ _ (FramedHom.mk U hU)).1
    ⟨_, _, _, _, _, _, S, T, U, isClassOf_mk S hS, isClassOf_mk T hT, isClassOf_mk U hU, h⟩]
  exact isClassOf_mk U hU

/-- The class of the `n`-th power of the twist of the strand of sign `s` is the class of the
vertical strand of the letter `s` with `n` further full turns of the blackboard framing. -/
theorem isClassOf_real_twistAut_zpow_twistArcs (s : Bool) (n : ℤ) {k : Fin 1 → ℤ}
    (hk : k 0 = n) :
    (G.real (twistAut s ^ n).hom).IsClassOf ((FramedTangleB.strands [s]).twistArcs k) := by
  obtain ⟨V, hV, hF⟩ := FramedTangleB.exists_turningFrame s (if s then n else -n)
  refine (G.isClassOf_real_twistAut_zpow s n hV hF).of_freeEndIsotopic
    (FramedTangleB.fixedEndIsotopic_of_framingNumber_eq hV (fun j => j.elim0)
      fun i => ?_).isotopic.freeEndIsotopic
  rw [Subsingleton.elim i 0, FramedTangleB.framingNumber_of_turningFrame_strands s _ hV hF,
    FramedTangleB.framingNumber_twistArcs_strands, hk]
  cases s <;> simp

/-- The class of a block of curls is the twist of the strand between the passive strands. -/
theorem wordClass_twistSlabs (n : ℤ) (s : Bool) (L R : List Bool)
    (h : IsPath (L ++ s :: R) (twistSlabs n s L R) (L ++ s :: R)) :
    G.wordClass (twistSlabs n s L R) h =
      G.tensor (strands L) (G.tensor (G.real (twistAut s ^ n).hom) (strands R)) := by
  rw [← G.real_ofWord, ofWord_twistSlabs_eq]
  exact (G.real_whiskerLeft _ _).trans (congrArg _ (G.real_whiskerRight _ _))

/-- The twist of a strand between passive strands is the class of the vertical strands with
`n` further full turns of the blackboard framing on that strand. -/
theorem isClassOf_tensor_twistArcs (n : ℤ) (s : Bool) (L R : List Bool) :
    (G.tensor (strands L) (G.tensor (G.real (twistAut s ^ n).hom) (strands R))).IsClassOf
      ((FramedTangleB.strands (L ++ s :: R)).twistArcs
        fun i => if (i : ℕ) = L.length then n else 0) := by
  have hR : (G.tensor (G.real (twistAut s ^ n).hom) (strands R)).IsClassOf
      ((FramedTangleB.strands (s :: R)).twistArcs fun i => if (i : ℕ) = 0 then n else 0) := by
    rcases eq_or_ne R [] with rfl | hR
    · have e : G.tensor (G.real (twistAut s ^ n).hom) (strands []) =
          G.real (twistAut s ^ n).hom := eq_of_heq (G.tensor_strands_nil _)
      rw [e]
      exact G.isClassOf_real_twistAut_zpow_twistArcs s n (by simp)
    · refine G.isClassOf_tensor
        (G.isClassOf_real_twistAut_zpow_twistArcs s n (k := fun _ => n) rfl)
        (isClassOf_mk _ _)
        ((FramedTangleB.twistArcs_zero (FramedTangleB.strands R)) ▸
          FramedTangleB.isTensor_twistArcs_strands [s] R (by simp) hR (κ := fun _ => n)
            (κ' := fun _ => 0) (κ'' := fun i => if i = 0 then n else 0)
            (fun i hi => ?_) (fun i _ => ?_))
      · have : i = 0 := by simpa using hi
        simp [this]
      · simp
  rcases eq_or_ne L [] with rfl | hL
  · rw [G.strands_nil_tensor]
    exact hR
  · refine G.isClassOf_tensor (isClassOf_mk _ _) hR
      ((FramedTangleB.twistArcs_zero (FramedTangleB.strands L)) ▸
        FramedTangleB.isTensor_twistArcs_strands L (s :: R) hL (by simp) (κ := fun _ => 0)
          (κ' := fun i => if i = 0 then n else 0)
          (κ'' := fun i => if i = L.length then n else 0) (fun i hi => ?_) (fun i _ => ?_))
    · simp [hi.ne]
    · simp

end Stacking

end FramedHom

end TangleB
