/-
Families which change one rectangle of a relative framed link near one of its ends.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.JunctionFamily
import Canon.Lemmas.Skein.Relative.EndNormal.Surgery

/-!
# End families

An *end family* of a parametrised relative framed link is a family of relative framed links
which changes only one rectangle, and this only in the half next to one of its ends
(`Skein.IsEndFamily`).  The junction of two parametrisations at an end and the surgery which
puts a collar at the end are end families, and so is the one followed by the other.

## Main results

* `Skein.IsEndFamily.trans`: end families at one end, run through one after the other.
* `Skein.IsRelLinkParam.exists_endSurgery_pair`: a parametrised link and two parametrised
  links which agree with it near a framed point are joined by end families to links which are
  collared at this framed point and differ from the old ones by one surgery.
* `Skein.IsRelLinkParam.exists_isEndFamily_of_eq`: two parametrisations of one link are joined
  by end families to collared parametrisations of one link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

variable (I) in
/-- The rectangles `R v` are an *end family* of the parametrised relative framed link `(b, a)`
at the end `e` of its rectangle `j`: with `R v` in the place of `a j` the bands are a family of
relative framed links, the family begins with the rectangle `a j`, and it changes the rectangle
only in the half next to the end `e`. -/
def IsEndFamily (ξ : Fin k → ℝ → W) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (j : Fin m) (e : Bool) (R : ℝ → ℝ × ℝ → W) : Prop :=
  IsRelFamily I univ ξ (fun _ => b) (fun v => Function.update a j (R v)) ∧
  (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, R 0 q = a j q) ∧
  ∀ v, ∀ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, endGerm (R v) e q = endGerm (a j) e q

/-- Two end families at the same end, the second beginning where the first ends, run through
one after the other, are an end family. -/
theorem IsEndFamily.trans {j : Fin m} {e : Bool} {A R : ℝ → ℝ × ℝ → W}
    (hA : IsEndFamily I ξ b a j e A)
    (hR : IsEndFamily I ξ b (Function.update a j (A 1)) j e R) :
    IsEndFamily I ξ b a j e (KRel.timeConcat A R) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hR1, hR2, hR3⟩ := hR
  have hR2' : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, R 0 q = A 1 q := fun q hq => by
    rw [hR2 q hq, Function.update_self]
  have hR3' : ∀ v, ∀ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      endGerm (R v) e q = endGerm (A 1) e q := fun v q hq => by
    rw [hR3 v q hq, Function.update_self]
  refine ⟨?_, fun q hq => ?_, fun u q hq => ?_⟩
  · have h := hA1.trans hR1 rfl (fun j' p hp => by
      by_cases hj : j' = j
      · subst hj
        simp only [Function.update_self]
        exact (hR2' p hp).symm
      · simp only [Function.update_of_ne hj])
    have hb : KRel.timeConcat (fun _ : ℝ => b) (fun _ : ℝ => b) = fun _ => b := by
      funext u
      by_cases hu : u ≤ 1 / 2
      · rw [KRel.timeConcat_of_le hu]
      · rw [KRel.timeConcat_of_not_le hu]
    have ha : KRel.timeConcat (fun v => Function.update a j (A v))
        (fun v => Function.update (Function.update a j (A 1)) j (R v)) =
        fun u => Function.update a j (KRel.timeConcat A R u) := by
      funext u
      by_cases hu : u ≤ 1 / 2
      · rw [KRel.timeConcat_of_le hu, KRel.timeConcat_of_le hu]
      · rw [KRel.timeConcat_of_not_le hu, KRel.timeConcat_of_not_le hu, Function.update_idem]
    rwa [hb, ha] at h
  · rw [KRel.timeConcat_zero]
    exact hA2 q hq
  · by_cases hu : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu]
      exact hA3 _ q hq
    · rw [KRel.timeConcat_of_not_le hu, hR3' _ q hq]
      exact hA3 1 q hq

/-- **Surgery on an end, for a link and two links which agree with it near the end.**  Let
`(b, a)` parametrise a relative framed link whose rectangle `j`, read from its end `e`, starts
on the framed point `ξ i`, let `G` be a collar of the piece `[c, 1]` of `ξ i`, and `V` an open
set which contains the framed point.  Let two more parametrised relative framed links agree
with the first as sets in `V`, each with an end on `ξ i`.  Then each of the three links is
joined by an end family to a link which is collared over `[c₁, 1]` to one depth `ε`, and the
three new links are the old ones with one set `Z ⊆ V` taken out and one set `Y ⊆ V` put in;
the rectangle of the first link is not changed at its points outside `V`. -/
theorem IsRelLinkParam.exists_endSurgery_pair (hξ : IsFramedPoints I univ ξ) {i : Fin k}
    {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {V : Set W} (hV : IsOpen V) (hVξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ V)
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W} {a₁ : Fin m₁ → ℝ × ℝ → W}
    (hp₁ : IsRelLinkParam I univ ξ b₁ a₁) {j₁ : Fin m₁} {e₁ : Bool}
    (hje₁ : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j₁) e₁ (0, t) = ξ i t)
    (hL₁ : (bandSet b₁ ∪ arcSet a₁) ∩ V = (bandSet b ∪ arcSet a) ∩ V)
    {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → W} {a₂ : Fin m₂ → ℝ × ℝ → W}
    (hp₂ : IsRelLinkParam I univ ξ b₂ a₂) {j₂ : Fin m₂} {e₂ : Bool}
    (hje₂ : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j₂) e₂ (0, t) = ξ i t)
    (hL₂ : (bandSet b₂ ∪ arcSet a₂) ∩ V = (bandSet b ∪ arcSet a) ∩ V) :
    ∃ (ε : ℝ) (Z Y : Set W) (R R₁ R₂ : ℝ → ℝ × ℝ → W), 0 < ε ∧ Z ⊆ V ∧ Y ⊆ V ∧
      IsEndFamily I ξ b a j e R ∧ IsEndFamily I ξ b₁ a₁ j₁ e₁ R₁ ∧
      IsEndFamily I ξ b₂ a₂ j₂ e₂ R₂ ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a j (R 1)) j e ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a₁ j₁ (R₁ 1)) j₁ e₁ ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a₂ j₂ (R₂ 1)) j₂ e₂ ∧
      bandSet b ∪ arcSet (Function.update a j (R 1)) = ((bandSet b ∪ arcSet a) \ Z) ∪ Y ∧
      bandSet b₁ ∪ arcSet (Function.update a₁ j₁ (R₁ 1)) =
        ((bandSet b₁ ∪ arcSet a₁) \ Z) ∪ Y ∧
      bandSet b₂ ∪ arcSet (Function.update a₂ j₂ (R₂ 1)) =
        ((bandSet b₂ ∪ arcSet a₂) \ Z) ∪ Y ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∉ V → R 1 q = a j q := by
  -- the junctions of the two recipients with the donor
  obtain ⟨η₁, hη₁, hη₁', A₁, hA₁f, hA₁0, hA₁d, hA₁s, hA₁g⟩ :=
    hp₁.exists_junction_family hp hV hVξ hL₁ hje₁ hje (η₀ := 1 / 2) (by norm_num)
  obtain ⟨η₂, hη₂, hη₂', A₂, hA₂f, hA₂0, hA₂d, hA₂s, hA₂g⟩ :=
    hp₂.exists_junction_family hp hV hVξ hL₂ hje₂ hje (η₀ := 1 / 2) (by norm_num)
  -- the surgery, to a depth at which both junctions have the end of the donor
  obtain ⟨η, ε, hη, hηlt, hε, Z, Y, hZ, hY, hrec⟩ :=
    hp.exists_endSurgery hξ hG hcc hje hV hVξ (lt_min hη₁ hη₂)
  have hη12 : η < 1 / 2 := hηlt.trans_le ((min_le_left _ _).trans hη₁')
  have hhalf : ∀ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, η < q.1 :=
    fun q hq => hη12.trans_le hq.1.1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨R, hRf, hR0, hRd, -, hRs, hRc, hRV⟩ := hrec hp (fun q _ => rfl) inter_subset_left
  have hlink₁ : IsRelLinkParam I univ ξ b₁ (Function.update a₁ j₁ (A₁ 1)) := hA₁f.2.2 1 h1
  have hlink₂ : IsRelLinkParam I univ ξ b₂ (Function.update a₂ j₂ (A₂ 1)) := hA₂f.2.2 1 h1
  obtain ⟨R₁, hR₁f, hR₁0, hR₁d, -, hR₁s, hR₁c, -⟩ := hrec hlink₁ (j' := j₁)
    (e' := e₁) (fun q hq => by
      rw [Function.update_self]
      exact hA₁g q ⟨⟨hq.1.1, hq.1.2.trans (hηlt.le.trans (min_le_left _ _))⟩, hq.2⟩)
    (by rw [hA₁s, hL₁]; exact inter_subset_left)
  obtain ⟨R₂, hR₂f, hR₂0, hR₂d, -, hR₂s, hR₂c, -⟩ := hrec hlink₂ (j' := j₂)
    (e' := e₂) (fun q hq => by
      rw [Function.update_self]
      exact hA₂g q ⟨⟨hq.1.1, hq.1.2.trans (hηlt.le.trans (min_le_right _ _))⟩, hq.2⟩)
    (by rw [hA₂s, hL₂]; exact inter_subset_left)
  rw [Function.update_idem] at hR₁s hR₁c hR₂s hR₂c
  rw [hA₁s] at hR₁s
  rw [hA₂s] at hR₂s
  have hE₁ : IsEndFamily I ξ b₁ a₁ j₁ e₁ (KRel.timeConcat A₁ R₁) :=
    IsEndFamily.trans ⟨hA₁f, hA₁0, fun v q hq => hA₁d v q.1 hq.1 q.2 hq.2⟩
      ⟨hR₁f, hR₁0, fun v q hq => hR₁d v q (hhalf q hq)⟩
  have hE₂ : IsEndFamily I ξ b₂ a₂ j₂ e₂ (KRel.timeConcat A₂ R₂) :=
    IsEndFamily.trans ⟨hA₂f, hA₂0, fun v q hq => hA₂d v q.1 hq.1 q.2 hq.2⟩
      ⟨hR₂f, hR₂0, fun v q hq => hR₂d v q (hhalf q hq)⟩
  refine ⟨ε, Z, Y, R, KRel.timeConcat A₁ R₁, KRel.timeConcat A₂ R₂, hε, hZ, hY,
    ⟨hRf, hR0, fun v q hq => hRd v q (hhalf q hq)⟩, hE₁, hE₂, hRc, ?_, ?_, hRs, ?_, ?_, hRV⟩
  · rw [KRel.timeConcat_one]
    exact hR₁c
  · rw [KRel.timeConcat_one]
    exact hR₂c
  · rw [KRel.timeConcat_one]
    exact hR₁s
  · rw [KRel.timeConcat_one]
    exact hR₂s

/-- **Two parametrisations of one link.**  Two parametrisations of one relative framed link,
each with an end on the framed point `ξ i`, are joined by end families to two parametrisations
of one link which are collared at that end over `[c₁, 1]`, to one depth. -/
theorem IsRelLinkParam.exists_isEndFamily_of_eq (hξ : IsFramedPoints I univ ξ) {i : Fin k}
    {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (hp' : IsRelLinkParam I univ ξ b' a') {j' : Fin m'} {e' : Bool}
    (hje' : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j') e' (0, t) = ξ i t)
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') :
    ∃ (ε : ℝ) (R R' : ℝ → ℝ × ℝ → W), 0 < ε ∧ IsEndFamily I ξ b a j e R ∧
      IsEndFamily I ξ b' a' j' e' R' ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a j (R 1)) j e ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a' j' (R' 1)) j' e' ∧
      bandSet b ∪ arcSet (Function.update a j (R 1)) =
        bandSet b' ∪ arcSet (Function.update a' j' (R' 1)) := by
  obtain ⟨ε, Z, Y, R, R', -, hε, -, -, hR, hR', -, hc, hc', -, hs, hs', -, -⟩ :=
    hp.exists_endSurgery_pair hξ hG hcc hje isOpen_univ (fun _ _ => mem_univ _) hp' hje'
      (by rw [hL]) hp' hje' (by rw [hL])
  exact ⟨ε, R, R', hε, hR, hR', hc, hc', by rw [hs, hs', hL]⟩

end Skein
