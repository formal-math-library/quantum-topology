/-
The relative Kauffman skein module of the cylinder: the map of a motion of the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Basic
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedRelations
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Deepen
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ShellFamily
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ShellRelations

/-!
# The map of a motion of the framed points

A motion of the framed points on the lateral surface of the cylinder induces a surjective linear
map between the relative Kauffman skein modules, divided by the relations removing a trivial
component, of the framed points at its two ends; the map sends the class of a link of rectangles
to the class of a link of rectangles with the same matching.

The map sends the class of a coned link to the class of its shell along the motion.  It is onto
because the shell along the motion of the shell along the reversed motion is one shell, for a
time function that goes there and back, which is contracted to the shell of the motion that does
not move.

## Main results

* `Skein.RelKauffmanCylinder.exists_classFunction`: a function of coned links that is constant
  along families of coned links is a function of isotopy classes.
* `Skein.RelKauffmanCylinder.shellSet_shellSet`: the shell of a shell is a shell.
* `Skein.RelKauffmanCylinder.exists_linearMap_shellSet`: the linear map of a motion, with its
  values on the coned links.
* `Skein.RelKauffmanCylinder.quot_mk_shellSet_reverse`: the shell along a motion of the shell
  along the reversed motion of a coned link is isotopic to the link.
* `Skein.RelKauffmanCylinder.exists_linearMap_of_motion`: the map is onto and keeps the matchings.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Functions of coned links -/

/-- **Functions of coned links descend to isotopy classes.**  A function of sets that takes
the same value at the two ends of every family of coned relative links induces a function of
isotopy classes of relative links: its value at a class is the value at any coned link of the
class.  From `exists_isConedLink` and `exists_eqvGen_conedStep`. -/
theorem exists_classFunction {k : ℕ} (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {X : Type*}
    (Ψ : Set E3 → X) (hΨ : ∀ ε : ℝ, 0 < ε → ∀ L L' : Set E3, ConedStep ξ ε L L' → Ψ L = Ψ L') :
    ∃ Ψ' : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ → X,
      ∀ (K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (ε : ℝ), 0 < ε →
      IsConedLink ξ ε K.1 → Ψ' (Quot.mk _ K) = Ψ K.1 := by
  classical
  -- a coned link in every class
  have hex : ∀ c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ, ∃ K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      (∃ ε : ℝ, 0 < ε ∧ IsConedLink ξ ε K.1) ∧ Quot.mk _ K = c := by
    intro c
    induction c using Quot.inductionOn with
    | h L =>
      obtain ⟨ε, L', hε, hL', hiso⟩ := exists_isConedLink ξ hξ hside L.2
      obtain ⟨n, m, b, a, hpar, -, rfl⟩ := id hL'
      have hq : (Quot.mk _ (⟨_, n, m, b, a, hpar, rfl⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) :
          Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L :=
        (Quot.sound (Relation.EqvGen.rel L ⟨_, n, m, b, a, hpar, rfl⟩ hiso)).symm
      exact ⟨⟨_, n, m, b, a, hpar, rfl⟩, ⟨ε, hε, hL'⟩, hq⟩
  choose rep hrep hrepc using hex
  have hgen : ∀ ε₁ : ℝ, 0 < ε₁ → ∀ x y : Set E3, Relation.EqvGen (ConedStep ξ ε₁) x y →
      Ψ x = Ψ y := by
    intro ε₁ hε₁ x y hchain
    induction hchain with
    | rel x y h => exact hΨ ε₁ hε₁ x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun c => Ψ (rep c).1, fun K ε hε hK => ?_⟩
  obtain ⟨ε₀, hε₀, hK₀⟩ := hrep (Quot.mk _ K)
  obtain ⟨ε₁, hε₁, hchain⟩ := exists_eqvGen_conedStep ξ hξ hside hε₀ hε hK₀ hK
    (hrepc (Quot.mk _ K))
  exact hgen ε₁ hε₁ _ _ hchain

/-! ## Motions and time functions -/

/-- A motion of framed points run through backwards is a motion. -/
theorem IsMotion.reverse {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) :
    IsMotion fun h => P (1 - h) := by
  refine ⟨fun i => ?_, fun h hh => hP.framed (1 - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩,
    fun h hh => hP.side (1 - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩⟩
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 : ℝ) - q.1, q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact (hP.contDiffOn i).comp hφ.contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

/-- The standard time function of a shell between the radii `1/2` and `1`: a smooth step from
`0` to `1` between the radii `5/8` and `7/8`. -/
def stdShellTime (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 5 / 2)

/-- The standard time function is smooth. -/
theorem contDiff_stdShellTime : ContDiff ℝ ∞ stdShellTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The standard time function vanishes up to the radius `5/8`. -/
theorem stdShellTime_of_le {r : ℝ} (hr : r ≤ 5 / 8) : stdShellTime r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The standard time function is `1` from the radius `7/8` on. -/
theorem stdShellTime_of_ge {r : ℝ} (hr : 7 / 8 ≤ r) : stdShellTime r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The values of the standard time function lie in `[0, 1]`. -/
theorem stdShellTime_mem (r : ℝ) : stdShellTime r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The standard time function is a time function of a shell between the radii `1/2` and `1`,
from the time `0` to the time `1`. -/
theorem isShellTime_stdShellTime : IsShellTime (1 / 2) (1 / 8) stdShellTime 0 1 where
  radius := by norm_num
  contDiff := contDiff_stdShellTime
  mem := stdShellTime_mem
  inner r hr := stdShellTime_of_le (by linarith)
  outer r hr := stdShellTime_of_ge (by linarith)

/-- The time function that goes there and back, scaled down to nothing: the functions
`(1 - v) (g (2 r) - g r)`, for the standard time function `g` and `v` in `[0, 1]`, are time
functions of a shell between the radii `1/4` and `1` that begin and end at the time `0`. -/
theorem isShellTime_thereAndBack {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsShellTime (1 / 4) (1 / 16) (fun r => (1 - v) * (stdShellTime (2 * r) - stdShellTime r))
      0 0 where
  radius := by norm_num
  contDiff := contDiff_const.mul
    ((contDiff_stdShellTime.comp (contDiff_const.mul contDiff_id)).sub contDiff_stdShellTime)
  mem r := by
    have h4 : 0 ≤ stdShellTime (2 * r) - stdShellTime r ∧
        stdShellTime (2 * r) - stdShellTime r ≤ 1 := by
      rcases le_total r (5 / 8) with hr | hr
      · rw [stdShellTime_of_le hr, sub_zero]
        exact stdShellTime_mem _
      · rw [stdShellTime_of_ge (by linarith : 7 / 8 ≤ 2 * r)]
        exact ⟨by linarith [(stdShellTime_mem r).2], by linarith [(stdShellTime_mem r).1]⟩
    exact ⟨mul_nonneg (by linarith [hv.2]) h4.1, mul_le_one₀ (by linarith [hv.1]) h4.1 h4.2⟩
  inner r hr := by
    rw [stdShellTime_of_le (by linarith : 2 * r ≤ 5 / 8),
      stdShellTime_of_le (by linarith : r ≤ 5 / 8), sub_zero, mul_zero]
  outer r hr := by
    rw [stdShellTime_of_ge (by linarith : 7 / 8 ≤ 2 * r),
      stdShellTime_of_ge (by linarith : 7 / 8 ≤ r), sub_self, mul_zero]

/-! ## Shells of shells -/

/-- **The shell of a shell is a shell.**  The shell along `P'`, with inner radius `ρ'` and time
function `g'`, of the shell of `L` along `P`, with inner radius `ρ` and time function `g`, is the
shell of `L` with inner radius `ρ' ρ` along any motion `Q` with a time function `g''` that runs
through the inner shell, made smaller, between the radii `ρ' ρ` and `ρ'`, and through the outer
shell between the radii `ρ'` and `1`. -/
theorem shellSet_shellSet {k : ℕ} {P P' Q : ℝ → Fin k → ℝ → E3} {ρ ρ' : ℝ} {g g' g'' : ℝ → ℝ}
    (hρ : ρ ≤ 1) (hρ' : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hin : ∀ r ∈ Icc ρ 1, Q (g'' (ρ' * r)) = P (g r))
    (hout : ∀ r ∈ Icc ρ' 1, Q (g'' r) = P' (g' r)) (L : Set E3) :
    shellSet P' ρ' g' (shellSet P ρ g L) = shellSet Q (ρ' * ρ) g'' L := by
  ext p
  simp only [shellSet, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨q, ⟨q', hq', rfl⟩ | ⟨i, r, hr, t, ht, rfl⟩, rfl⟩ | ⟨i, r, hr, t, ht, rfl⟩)
    · exact Or.inl ⟨q', hq', (homothety_homothety ρ' ρ q').symm⟩
    · refine Or.inr ⟨i, ρ' * r, ⟨mul_le_mul_of_nonneg_left hr.1 hρ'.le, ?_⟩, t, ht, ?_⟩
      · calc ρ' * r ≤ ρ' * 1 := mul_le_mul_of_nonneg_left hr.2 hρ'.le
          _ ≤ 1 := by rw [mul_one]; exact hρ'1
      · rw [homothety_homothety, hin r hr]
    · refine Or.inr ⟨i, r, ⟨le_trans ?_ hr.1, hr.2⟩, t, ht, ?_⟩
      · calc ρ' * ρ ≤ ρ' * 1 := mul_le_mul_of_nonneg_left hρ hρ'.le
          _ = ρ' := mul_one ρ'
      · rw [hout r hr]
  · rintro (⟨q, hq, rfl⟩ | ⟨i, r, hr, t, ht, rfl⟩)
    · exact Or.inl ⟨homothety ρ q, Or.inl ⟨q, hq, rfl⟩, homothety_homothety ρ' ρ q⟩
    · rcases le_total r ρ' with hle | hle
      · have hr' : r / ρ' ∈ Icc ρ 1 :=
          ⟨(le_div_iff₀ hρ').2 (by rw [mul_comm]; exact hr.1), (div_le_one hρ').2 hle⟩
        have hmul : ρ' * (r / ρ') = r := mul_div_cancel₀ r hρ'.ne'
        refine Or.inl ⟨homothety (r / ρ') (P (g (r / ρ')) i t),
          Or.inr ⟨i, r / ρ', hr', t, ht, rfl⟩, ?_⟩
        rw [homothety_homothety, ← hin (r / ρ') hr', hmul]
      · exact Or.inr ⟨i, r, ⟨hle, hr.2⟩, t, ht, by rw [hout r ⟨hle, hr.2⟩]⟩

/-! ## Coned links are relative links -/

/-- A coned link of rectangles is a coned link. -/
theorem IsConedMatched.isConedLink {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3} {ε : ℝ}
    {m : Equiv.Perm (Fin (2 * n))} {L : Set E3} (h : IsConedMatched ξ ε m L) :
    IsConedLink ξ ε L := by
  obtain ⟨a, hpar, hcone, rfl, -⟩ := h
  refine ⟨0, n, fun i => i.elim0, a, hpar, hcone, ?_⟩
  ext p
  simp only [bandSet, mem_union, mem_ofPred_eq]
  exact ⟨fun hp => Or.inr hp, fun hp => hp.elim (fun ⟨i, _⟩ => i.elim0) id⟩

/-- A coned link of rectangles is a link of rectangles. -/
theorem IsConedMatched.isMatched {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3} {ε : ℝ}
    {m : Equiv.Perm (Fin (2 * n))} {L : Set E3} (h : IsConedMatched ξ ε m L) :
    IsMatched ξ m L := by
  obtain ⟨a, hpar, -, hL, hm⟩ := h
  exact ⟨a, hpar, hL, hm⟩

/-- The two ends of a family of coned links are coned links. -/
theorem ConedStep.isConedLink {k : ℕ} {ξ : Fin k → ℝ → E3} {ε : ℝ} {L L' : Set E3}
    (h : ConedStep ξ ε L L') : IsConedLink ξ ε L ∧ IsConedLink ξ ε L' := by
  obtain ⟨n, m, b, a, ⟨-, -, hpar⟩, hcone, hL, hL'⟩ := h
  exact ⟨⟨n, m, b 0, a 0, hpar 0 ⟨le_rfl, zero_le_one⟩, hcone 0 ⟨le_rfl, zero_le_one⟩, hL⟩,
    ⟨n, m, b 1, a 1, hpar 1 ⟨zero_le_one, le_rfl⟩, hcone 1 ⟨zero_le_one, le_rfl⟩, hL'⟩⟩

/-- The four links of a coned Kauffman quadruple are coned links. -/
theorem IsConedQuadruple.isConedLink {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {k : ℕ}
    {ξ : Fin k → ℝ → E3} {ε : ℝ} {Lp Lm L0 Li : Set E3}
    (h : IsConedQuadruple o ξ ε Lp Lm L0 Li) :
    IsConedLink ξ ε Lp ∧ IsConedLink ξ ε Lm ∧ IsConedLink ξ ε L0 ∧ IsConedLink ξ ε Li := by
  obtain ⟨h0, hi, φ, -, -, ⟨n, m, b, a, hpar, hcone, hLp, -⟩,
    ⟨n', m', b', a', hpar', hcone', hLm, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hcone, hLp⟩, ⟨n', m', b', a', hpar', hcone', hLm⟩, h0, hi⟩

/-- The two links of a coned twist of the framing are coned links. -/
theorem IsConedTwist.isConedLink {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {k : ℕ}
    {ξ : Fin k → ℝ → E3} {ε : ℝ} {L L' : Set E3} (h : IsConedTwist o ξ ε L L') :
    IsConedLink ξ ε L ∧ IsConedLink ξ ε L' := by
  obtain ⟨h', φ, -, -, ⟨n, m, b, a, hpar, hcone, hL, -⟩, -⟩ := h
  exact ⟨⟨n, m, b, a, hpar, hcone, hL⟩, h'⟩

/-- The two ends of an isotopy of relative links are relative links. -/
theorem isRelLink_of_relIsotopic {k : ℕ} {ξ : Fin k → ℝ → E3} {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L ∧ Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L' := by
  obtain ⟨n, m, b, a, -, -, hpar, hL, hL'⟩ := h
  exact ⟨⟨n, m, b 0, a 0, hpar 0 ⟨le_rfl, zero_le_one⟩, hL⟩,
    ⟨n, m, b 1, a 1, hpar 1 ⟨zero_le_one, le_rfl⟩, hL'⟩⟩

/-! ## The linear map of a motion -/

/-- **The linear map of a motion.**  A motion `P` of the framed points and a time function from
the time `0` to the time `1` give a linear map between the quotient modules of the framed points
at the two ends of the motion, which sends the class of every coned link to the class of its
shell.  The class of the shell depends only on the isotopy class of the coned link, by
`exists_classFunction` and
`relIsotopic_shellSet`; the shells of the relations between coned links are relations, by
`isRelKauffmanQuadruple_shellSet`, `isRelFramingTwist_shellSet` and `isRelTrivialUnion_shellSet`,
and
every relation is isotopic to one between coned links, by `exists_isConedQuadruple`,
`exists_isConedTwist` and `exists_isConedTrivialUnion`. -/
theorem exists_linearMap_shellSet (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*}
    [CommRing R] (a x : Rˣ) {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ρ κ : ℝ}
    {g : ℝ → ℝ} (hg : IsShellTime ρ κ g 0 1) :
    ∃ f : (Directed.RelKauffmanSkeinModule o cyl (P 0) R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl (P 0) R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl (P 1) R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl (P 1) R a x),
      ∀ (K : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0)) (ε : ℝ), 0 < ε → IsConedLink (P 0) ε K.1 →
        ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P 1) (shellSet P ρ g K.1),
          f (qmk o (P 0) a x K) = qmk o (P 1) a x ⟨_, h⟩ := by
  classical
  have hξ : IsFramedPoints 𝓘(ℝ, E3) cyl (P 0) := hP.framed 0 ⟨le_rfl, zero_le_one⟩
  have hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P 0 i t 0 ^ 2 + P 0 i t 1 ^ 2 = 1 :=
    hP.side 0 ⟨le_rfl, zero_le_one⟩
  -- the class of the shell of a coned link depends only on the class of the link
  obtain ⟨Ψ, hΨ⟩ := exists_classFunction (P 0) hξ hside
    (fun K : Set E3 => if h : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P 1) (shellSet P ρ g K) then
      qmk o (P 1) a x ⟨_, h⟩ else 0) (fun ε hε L L' hstep => by
      have hiso := relIsotopic_shellSet hP hg hε hstep
      rw [dif_pos (isRelLink_of_relIsotopic hiso).1, dif_pos (isRelLink_of_relIsotopic hiso).2]
      exact congrArg
        (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl (P 1) R a x).mkQ
        (Directed.RelKauffmanSkeinModule.mk_eq_mk_of_relIsotopic o cyl (P 1) R a x
          (L := ⟨_, (isRelLink_of_relIsotopic hiso).1⟩)
          (L' := ⟨_, (isRelLink_of_relIsotopic hiso).2⟩) hiso))
  have hcone : ∀ (K : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0)) (ε : ℝ), 0 < ε →
      IsConedLink (P 0) ε K.1 →
      ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P 1) (shellSet P ρ g K.1),
        Ψ (Quot.mk _ K) = qmk o (P 1) a x ⟨_, h⟩ :=
    fun K ε hε hK h => (hΨ K ε hε hK).trans (dif_pos h)
  -- its value at the class of a link isotopic to a coned link
  have hval : ∀ (L : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0)) (K : Set E3) (ε : ℝ), 0 < ε →
      IsConedLink (P 0) ε K → Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (P 0) L.1 K →
      ∀ h : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P 1) (shellSet P ρ g K),
        Ψ (Quot.mk _ L) = qmk o (P 1) a x ⟨_, h⟩ := by
    intro L K ε hε hK hiso h
    have hq : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (P 0)) =
        Quot.mk _ ⟨K, hK.isRelLink⟩ :=
      Quot.sound (Relation.EqvGen.rel L ⟨K, hK.isRelLink⟩ hiso)
    rw [hq]
    exact hcone ⟨K, hK.isRelLink⟩ ε hε hK h
  -- the three relations
  have hquad : ∀ Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0),
      Directed.IsRelKauffmanQuadruple o cyl (P 0) Lp.1 Lm.1 L0.1 Li.1 →
      Ψ (Quot.mk _ Lp) + Ψ (Quot.mk _ Lm) = (x : R) • (Ψ (Quot.mk _ L0) + Ψ (Quot.mk _ Li)) := by
    intro Lp Lm L0 Li h
    obtain ⟨ε, Lp', Lm', L0', Li', hε, hq, ip, im, i0, ii⟩ :=
      exists_isConedQuadruple o (P 0) hξ hside h
    obtain ⟨cp, cm, c0, ci⟩ := hq.isConedLink
    obtain ⟨_, -, sp⟩ := isConedLink_shellSet hP hg hε cp
    obtain ⟨_, -, sm⟩ := isConedLink_shellSet hP hg hε cm
    obtain ⟨_, -, s0⟩ := isConedLink_shellSet hP hg hε c0
    obtain ⟨_, -, si⟩ := isConedLink_shellSet hP hg hε ci
    rw [hval Lp Lp' ε hε cp ip sp.isRelLink, hval Lm Lm' ε hε cm im sm.isRelLink,
      hval L0 L0' ε hε c0 i0 s0.isRelLink, hval Li Li' ε hε ci ii si.isRelLink]
    exact Directed.RelKauffmanSkeinModule.mkQ_mk_add_mkQ_mk_eq o cyl (P 1) R a x
      (Lp := ⟨_, sp.isRelLink⟩) (Lm := ⟨_, sm.isRelLink⟩) (L0 := ⟨_, s0.isRelLink⟩)
      (Li := ⟨_, si.isRelLink⟩) (isRelKauffmanQuadruple_shellSet o hP hg hε hq)
  have htwist : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0),
      Directed.IsRelFramingTwist o cyl (P 0) L.1 L'.1 →
      Ψ (Quot.mk _ L') = (a : R) • Ψ (Quot.mk _ L) := by
    intro L L' h
    obtain ⟨ε, K, K', hε, hq, iL, iL'⟩ := exists_isConedTwist o (P 0) hξ hside h
    obtain ⟨c, c'⟩ := hq.isConedLink
    obtain ⟨_, -, s⟩ := isConedLink_shellSet hP hg hε c
    obtain ⟨_, -, s'⟩ := isConedLink_shellSet hP hg hε c'
    rw [hval L K ε hε c iL s.isRelLink, hval L' K' ε hε c' iL' s'.isRelLink]
    exact Directed.RelKauffmanSkeinModule.mkQ_mk_eq_smul_mkQ_mk o cyl (P 1) R a x
      (L := ⟨_, s.isRelLink⟩) (L' := ⟨_, s'.isRelLink⟩)
      (isRelFramingTwist_shellSet o hP hg hε hq)
  have htriv : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl (P 0),
      Directed.IsRelTrivialUnion o cyl (P 0) L.1 L'.1 →
      Ψ (Quot.mk _ L') =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • Ψ (Quot.mk _ L) := by
    intro L L' h
    obtain ⟨ε, K, K', hε, hq, iL, iL'⟩ := exists_isConedTrivialUnion o (P 0) hξ hside h
    obtain ⟨_, -, s⟩ := isConedLink_shellSet hP hg hε hq.1
    obtain ⟨_, -, s'⟩ := isConedLink_shellSet hP hg hε hq.2.1
    rw [hval L K ε hε hq.1 iL s.isRelLink, hval L' K' ε hε hq.2.1 iL' s'.isRelLink]
    exact Directed.RelKauffmanSkeinModule.mkQ_mk_eq_of_isRelTrivialUnion o cyl (P 1) R a x
      (L := ⟨_, s.isRelLink⟩) (L' := ⟨_, s'.isRelLink⟩)
      (isRelTrivialUnion_shellSet o hP hg hε hq)
  -- the linear map, by the universal property of the quotient module
  obtain ⟨f, hf, -⟩ := Directed.RelKauffmanSkeinModule.existsUnique_linearMap_mkQ o cyl (P 0) R a x
    (fun L => Ψ (Quot.mk _ L))
    (fun L L' h => congrArg Ψ (Quot.sound (Relation.EqvGen.rel L L' h))) hquad htwist htriv
  exact ⟨f, fun K ε hε hK h => (hf K).trans (hcone K ε hε hK h)⟩

/-! ## There and back -/

/-- **There and back.**  Let `K` be a coned link for the framed points at the end of the motion
`P`.  The shell along `P` of the shell of `K` along the reversed motion has the isotopy class of
`K`: it is the shell of `K` along the reversed motion for a time function that goes there and
back, which is contracted through time functions, `relIsotopic_shellSet_time`, to the shell of `K`
for the motion
that does not move, and this has the class of `K` by `relIsotopic_shellSet_const`. -/
theorem quot_mk_shellSet_reverse {k : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P) {ε : ℝ}
    (hε : 0 < ε) {K : Set E3} (hK : IsConedLink (P 1) ε K)
    (h : Directed.IsRelLink 𝓘(ℝ, E3) cyl (P 1)
      (shellSet P (1 / 2) stdShellTime (shellSet (fun h => P (1 - h)) (1 / 2) stdShellTime K))) :
    (Quot.mk _ ⟨_, h⟩ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (P 1)) =
      Quot.mk _ ⟨K, hK.isRelLink⟩ := by
  have e0 : P (1 - 0) = P 1 := by rw [sub_zero]
  -- the shell of the shell is one shell
  have hset : shellSet P (1 / 2) stdShellTime
      (shellSet (fun h => P (1 - h)) (1 / 2) stdShellTime K) =
      shellSet (fun h => P (1 - h)) (1 / 4)
        (fun r => (1 - 0) * (stdShellTime (2 * r) - stdShellTime r)) K := by
    have h4 : (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    rw [h4]
    refine shellSet_shellSet (by norm_num) (by norm_num) (by norm_num) (fun r hr => ?_)
      (fun r hr => ?_) K
    · have h2 : 2 * (1 / 2 * r) = r := by ring
      rw [stdShellTime_of_le (by linarith [hr.2] : 1 / 2 * r ≤ 5 / 8), h2, sub_zero, sub_zero,
        one_mul]
    · rw [stdShellTime_of_ge (by linarith [hr.1] : 7 / 8 ≤ 2 * r), sub_zero, one_mul,
        sub_sub_cancel]
  -- the shell at the end of the contraction is the shell of the motion that does not move
  have hset' : shellSet (fun h => P (1 - h)) (1 / 4)
      (fun r => (1 - 1) * (stdShellTime (2 * r) - stdShellTime r)) K =
      shellSet (fun _ => P 1) (1 / 4) stdShellTime K := by
    have h1 : ∀ r : ℝ, P (1 - (1 - 1) * (stdShellTime (2 * r) - stdShellTime r)) = P 1 :=
      fun r => by rw [sub_self, zero_mul, sub_zero]
    simp only [shellSet, h1]
  -- the contraction
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - q.1) * (stdShellTime (2 * q.2) - stdShellTime q.2) :=
    (contDiff_const.sub contDiff_fst).mul
      ((contDiff_stdShellTime.comp (contDiff_const.mul contDiff_snd)).sub
        (contDiff_stdShellTime.comp contDiff_snd))
  have hstep := relIsotopic_shellSet_time (P := fun h => P (1 - h)) hP.reverse
    (G := fun v r => (1 - v) * (stdShellTime (2 * r) - stdShellTime r)) hG
    (fun v hv => isShellTime_thereAndBack hv) hε (L := K) (by rw [e0]; exact hK)
  rw [e0, hset'] at hstep
  -- deepening
  have hdeep := relIsotopic_shellSet_const (P 1) (hP.framed 1 ⟨zero_le_one, le_rfl⟩)
    (hP.side 1 ⟨zero_le_one, le_rfl⟩) (ρ := 1 / 4) (by norm_num) (by norm_num) hε hK
    stdShellTime
  have hsub : (⟨_, h⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl (P 1)) =
      ⟨_, (isRelLink_of_relIsotopic hstep).1⟩ := Subtype.ext hset
  rw [hsub]
  exact (Quot.sound (Relation.EqvGen.rel
      (⟨_, (isRelLink_of_relIsotopic hstep).1⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl (P 1))
      ⟨_, (isRelLink_of_relIsotopic hstep).2⟩ hstep)).trans
    (Quot.sound (Relation.EqvGen.rel (⟨K, hK.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl (P 1))
      ⟨_, (isRelLink_of_relIsotopic hstep).2⟩ hdeep)).symm

/-! ## The theorem -/

/-- **Moving the framed points does not change the module**: a motion of the framed points
gives a surjective linear map between the quotient modules that sends the class of a link of
rectangles to the class of a link of rectangles with the same matching.
Assembly: the map sends the class of `L` to the class of the shell `shellSet P (1/2) g K` of a
coned link `K` isotopic to `L` (`exists_isConedLink`; independent of `K` by
`exists_eqvGen_conedStep` + `relIsotopic_shellSet`); it is linear on
the free module, kills the relators by `exists_isConedQuadruple`, `exists_isConedTwist`,
`exists_isConedTrivialUnion` + `isRelKauffmanQuadruple_shellSet`, `isRelFramingTwist_shellSet` and
`isRelTrivialUnion_shellSet`, and is onto because the
shell along the reversed motion followed by the shell along the motion is the shell for a time
function that goes there and back, which is contracted by `relIsotopic_shellSet_time` to the shell
of the motion
that does not move, `relIsotopic_shellSet_const`. -/
theorem exists_linearMap_of_motion (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*}
    [CommRing R] (a x : Rˣ) {n : ℕ} {P : ℝ → Fin (2 * n) → ℝ → E3} (hP : IsMotion P)
    {ξ₀ ξ₁ : Fin (2 * n) → ℝ → E3} (h0 : P 0 = ξ₀) (h1 : P 1 = ξ₁) :
    ∃ f : (Directed.RelKauffmanSkeinModule o cyl ξ₀ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ₀ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ₁ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ₁ R a x),
      Function.Surjective f ∧
      ∀ (m : Equiv.Perm (Fin (2 * n))) (L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ₀), IsMatched ξ₀ m L.1 →
        ∃ L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ₁, IsMatched ξ₁ m L'.1 ∧
          f (qmk o ξ₀ a x L) = qmk o ξ₁ a x L' := by
  subst h0 h1
  obtain ⟨f, hf⟩ := exists_linearMap_shellSet o (R := R) a x hP isShellTime_stdShellTime
  refine ⟨f, ?_, fun m L hL => ?_⟩
  · -- onto: the classes of the links span, and each of them is a value
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← Directed.RelKauffmanSkeinModule.span_range_mkQ_mk_eq_top o cyl (P 1) R a x]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, rfl⟩
    -- a coned link isotopic to `L`, and its shell along the reversed motion
    obtain ⟨ε₁, K₁, hε₁, hK₁, hiso⟩ := exists_isConedLink (P 1)
      (hP.framed 1 ⟨zero_le_one, le_rfl⟩) (hP.side 1 ⟨zero_le_one, le_rfl⟩) L.2
    have e0 : P (1 - 0) = P 1 := by rw [sub_zero]
    have e1 : P (1 - 1) = P 0 := by rw [sub_self]
    obtain ⟨ε₀, hε₀, hK₀⟩ := isConedLink_shellSet (P := fun h => P (1 - h)) hP.reverse
      isShellTime_stdShellTime hε₁ (L := K₁) (by rw [e0]; exact hK₁)
    rw [e1] at hK₀
    obtain ⟨ε₂, -, hK₂⟩ := isConedLink_shellSet hP isShellTime_stdShellTime hε₀ hK₀
    refine ⟨qmk o (P 0) a x ⟨_, hK₀.isRelLink⟩, ?_⟩
    rw [hf ⟨_, hK₀.isRelLink⟩ ε₀ hε₀ hK₀ hK₂.isRelLink]
    have hcls : (Quot.mk _ ⟨_, hK₂.isRelLink⟩ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (P 1)) =
        Quot.mk _ L :=
      (quot_mk_shellSet_reverse hP hε₁ hK₁ hK₂.isRelLink).trans
        (Quot.sound (Relation.EqvGen.rel L ⟨K₁, hK₁.isRelLink⟩ hiso)).symm
    exact congrArg (fun c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (P 1) =>
      (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl (P 1) R a x).mkQ
        ((Submodule.span R (Directed.relKauffmanRelators o cyl (P 1) R a x)).mkQ
          (Finsupp.single c (1 : R)))) hcls
  · -- matchings: a coned link of rectangles isotopic to `L`, and its shell
    obtain ⟨ε, K, hε, hK, hiso⟩ := exists_isConedMatched (P 0)
      (hP.framed 0 ⟨le_rfl, zero_le_one⟩) (hP.side 0 ⟨le_rfl, zero_le_one⟩) hL
    obtain ⟨ε', -, hK'⟩ := isConedMatched_shellSet hP isShellTime_stdShellTime hε hK
    refine ⟨⟨_, hK'.isConedLink.isRelLink⟩, hK'.isMatched, ?_⟩
    have hq : qmk o (P 0) a x L = qmk o (P 0) a x ⟨K, hK.isConedLink.isRelLink⟩ :=
      congrArg (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl (P 0) R a x).mkQ
        (Directed.RelKauffmanSkeinModule.mk_eq_mk_of_relIsotopic o cyl (P 0) R a x hiso)
    rw [hq]
    exact hf ⟨K, hK.isConedLink.isRelLink⟩ ε hε hK.isConedLink _

end RelKauffmanCylinder

end Skein
