/-
Runs of pushed arcs in one group, and the simple foot of a class that is a run.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerCopies
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.HomotopicOff
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunAlgebra
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunFoot

/-!
# Classes that are runs

A function on path classes that is multiplicative turns the runs of pushed arcs into products of
the values of the arcs. When it is also one to one, a class between two corners with the value of
a run of different arcs, forwards or backwards, has a simple foot off the knot between the feet of
the corners.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.gauge_run`
* `Manifold3.SeifertIsotopy.IsPushed.gauge_arc_add`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_simpleFoot`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

section

variable {X : Type*} [TopologicalSpace X] {G : Type*}
  (V : ∀ {x y : X}, Path.Homotopic.Quotient x y → G)

/-- A function on classes does not see a renaming of the ends. -/
theorem gauge_cast {x y x' y' : X} (q : Path.Homotopic.Quotient x y) (hx : x' = x) (hy : y' = y) :
    V (q.cast hx hy) = V q := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Nor does it tell apart paths with the same values. -/
theorem gauge_eq_of_apply_eq {x y x' y' : X} (p : Path x y) (p' : Path x' y')
    (h : ∀ s, p' s = p s) :
    V (Path.Homotopic.Quotient.mk p') = V (Path.Homotopic.Quotient.mk p) := by
  obtain rfl : x' = x := by simpa using h 0
  obtain rfl : y' = y := by simpa using h 1
  rw [Path.ext (funext h)]

/-- Concatenations of paths with the same values have the same values. -/
theorem trans_apply_congr {x y z x' y' z' : X} {p : Path x y} {q : Path y z} {p' : Path x' y'}
    {q' : Path y' z'} (h₁ : ∀ s, p s = p' s) (h₂ : ∀ s, q s = q' s) (s : I) :
    p.trans q s = p'.trans q' s := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h₁ _, h₂ _]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {c d t : ℝ} {η : I} {H : Type*} [Group H]

namespace IsPushed

variable {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh t' : ℤ}
  (hp : IsPushed h γ Θ c d t Φ b sh t' η)
include hp

/-- The value of a run is the product of the values of its arcs. -/
theorem gauge_run (V : ∀ {x y : LevelOff h γ t}, Path.Homotopic.Quotient x y → H)
    (hmul : ∀ {x y z : LevelOff h γ t} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p') (l : ℤ) (k : ℕ) :
    V (Path.Homotopic.Quotient.mk (hp.run l k)) =
      arcRun (fun i => V (Path.Homotopic.Quotient.mk (hp.arc i))) sh l k := by
  rw [arcRun_natCast]
  induction k with
  | zero =>
    have h1 : V (Path.Homotopic.Quotient.mk (Path.refl (hp.base l))) = 1 := by
      have := hmul (Path.Homotopic.Quotient.refl (hp.base l))
        (Path.Homotopic.Quotient.refl (hp.base l))
      rw [Path.Homotopic.Quotient.refl_trans] at this
      rw [Path.Homotopic.Quotient.mk_refl]
      exact mul_eq_left.1 this.symm
    rw [gauge_eq_of_apply_eq V (Path.refl (hp.base l)) (hp.run l 0) fun s => rfl, h1]
    rfl
  | succ k ih =>
    rw [gauge_eq_of_apply_eq V ((hp.run l k).trans (hp.arc (l + k * sh))) (hp.run l (k + 1))
      fun s => rfl, Path.Homotopic.Quotient.mk_trans, hmul, ih]
    rfl

omit [Group H] in
/-- The values of the arcs are periodic. -/
theorem gauge_arc_add (V : ∀ {x y : LevelOff h γ t}, Path.Homotopic.Quotient x y → H)
    {S : Type} [TopologicalSpace S] {n : ℕ} {j : C(S, M)} {P : Finset S}
    {cc : ZMod n → C(I, S)} {U : Set M} {q : ℤ} (hs : IsGraphSide j P cc U Φ b sh q t') (l : ℤ) :
    V (Path.Homotopic.Quotient.mk (hp.arc (l + n))) =
      V (Path.Homotopic.Quotient.mk (hp.arc l)) :=
  gauge_eq_of_apply_eq V _ _ fun s => Subtype.ext <| Subtype.ext <| by
    rw [hp.coe_arc, hp.coe_arc, hs.period]
    exact congrArg (levelProj h Θ t) (pushPoint_shift Φ η _ _)

end IsPushed

namespace IsBandPushed

variable [T2Space M] {α : ℕ} {a : ℝ × ℝ → M} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)}
  {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' t₀ t₀' : ℤ} {c' d' ta : ℝ} {n : ℕ} [NeZero n]
  {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})}

/-- **The simple foot of a class that is a run.** The pushed side is `U`. -/
theorem exists_simpleFoot (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀')
    (B : IsBandMap γ α a) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ)
    (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
    (hP : IsArcGraph P cc) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    (V : ∀ {x y : LevelOff h γ t}, Path.Homotopic.Quotient x y → H)
    (hmul : ∀ {x y z : LevelOff h γ t} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ t} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {i l : ℤ} {D : ℤ} (hD : D ≠ 0) (hl : (n : ℤ) ∣ l - (i + D * (τ + e)))
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (C : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta l)))
    (hC : V C = arcRun (fun m => V (Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G he hta).arc m))) (τ + e) i D) :
    ∃ (R : Path (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta l)))
      (x : Path (hp.foot (G.bandCorner hta i)) (hp.foot (G.bandCorner hta l))),
      C = Path.Homotopic.Quotient.mk R ∧ IsSimplePath x ∧
      (∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ) ∧
      IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        (((hp.germ (G.bandCorner hta i)).trans (R.map continuous_subtype_val)).trans
          (hp.germ (G.bandCorner hta l)).symm) x := by
  set pa := hp.isPushed hS G he hta
  set sh := τ + e
  have hs := hS.isGraphSide hS' G B hp.continuous hUU hcompl he
  have hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ := hp.off
  have hends : ∀ v ∈ P, ∃ m, cc m 0 = v := fun v hv =>
    (G.exists_start B hv).elim fun m hm => ⟨_, hm⟩
  have hknot : ∀ z : {y : M // h y = ta},
      (⟨Subtype.val, continuous_subtype_val⟩ : C({y : M // h y = ta}, M)) z ∈ range γ → z ∈ P :=
    fun z hz => (G.vertices z).2 hz
  have hfoot : ∀ m, hp.foot (G.bandCorner hta m) = pa.corner m := fun m => Subtype.ext (by
    show levelProj h Θ t (a _) = levelProj h Θ t (Φ (coverMap (shrinkCover 0 (ψ _))))
    rw [shrinkCover_zero]
    exact congrArg (levelProj h Θ t) (hp.lift _ (G.bandCorner hta m).2.1).symm)
  have hgerm : ∀ m, (pa.germ m).cast (hfoot m) rfl = hp.germ (G.bandCorner hta m) := fun m =>
    Path.ext (funext fun s => rfl)
  have hdist' : ∀ x < D.natAbs, ∀ x' < D.natAbs, ∀ m : ℤ,
      ((m + x * sh : ℤ) : ZMod n) = ((m + x' * sh : ℤ) : ZMod n) → x = x' := by
    intro x hx x' hx' m hxx
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxx
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · refine absurd ?_ (hdist (x' - x) (by omega) (by omega))
      rw [Nat.cast_sub hlt.le]
      obtain ⟨z, hz⟩ := hxx
      exact ⟨z, by linear_combination hz⟩
    · exact heq
    · refine absurd ?_ (hdist (x - x') (by omega) (by omega))
      rw [Nat.cast_sub hgt.le]
      obtain ⟨z, hz⟩ := hxx
      exact ⟨-z, by linear_combination -hz⟩
  have hA : ∀ m, V (Path.Homotopic.Quotient.mk (pa.arc (m + n))) =
      V (Path.Homotopic.Quotient.mk (pa.arc m)) := fun m => pa.gauge_arc_add V hs m
  -- corners at the same place
  have hsame : ∀ {m m' : ℤ}, (n : ℤ) ∣ m' - m → pa.base m' = pa.base m ∧
      hp.foot (G.bandCorner hta m') = hp.foot (G.bandCorner hta m) ∧
      ∀ s, hp.germ (G.bandCorner hta m') s = hp.germ (G.bandCorner hta m) s := fun {m m'} hm => by
    have hcv := G.coverMap_bandCorner hS hta hm
    refine ⟨hp.push_congr hcv, Subtype.ext ?_, fun s => Subtype.ext ?_⟩
    · show levelProj h Θ t (a _) = levelProj h Θ t (a _)
      rw [← hp.lift _ (G.bandCorner hta m').2.1, hcv, hp.lift _ (G.bandCorner hta m).2.1]
    · show pushProj h Θ t Φ _ _ = pushProj h Θ t Φ _ _
      obtain ⟨z, hz⟩ := coverMap_eq_iff.1 hcv
      rw [hz]
      exact congrArg (levelProj h Θ t) (pushPoint_shift Φ _ z _)
  rcases Int.natAbs_eq D with hpos | hneg
  · -- forwards
    set k := D.natAbs
    obtain ⟨x, hx, hxoff, hrun, -⟩ := pa.exists_footPath hoff hs hP IsEmbedding.subtypeVal hends
      hta₀ (fun z => z.2) hdom hknot i (Nat.pos_of_ne_zero fun h0 => hD (by omega))
      fun x hx x' hx' => hdist' x hx x' hx' i
    obtain ⟨heb, hef, heg⟩ := hsame (m := i + k * sh) (m' := l) (by rwa [← hpos])
    refine ⟨(pa.run i k).cast rfl heb, x.cast (hfoot i) (hef.trans (hfoot _)), hinj _ _ ?_,
      fun s s' hss => hx s s' hss, hxoff, ?_⟩
    · rw [hC, hpos, ← pa.gauge_run V hmul]
      exact gauge_eq_of_apply_eq V ((pa.run i k).cast rfl heb) (pa.run i k) fun s => rfl
    · convert hrun.cast (hfoot i) (hef.trans (hfoot _)) using 1
      ext1
      funext s
      rw [Path.cast_coe]
      refine trans_apply_congr ?_ ?_ s
      · exact trans_apply_congr (fun _ => rfl) fun _ => rfl
      · exact fun u => heg (unitInterval.symm u)
  · -- backwards
    set k := D.natAbs
    obtain ⟨x, hx, hxoff, -, hrun⟩ := pa.exists_footPath hoff hs hP IsEmbedding.subtypeVal hends
      hta₀ (fun z => z.2) hdom hknot l (Nat.pos_of_ne_zero fun h0 => hD (by omega))
      fun x hx x' hx' => hdist' x hx x' hx' l
    obtain ⟨heb, hef, heg⟩ := hsame (m := l + k * sh) (m' := i) (by
      obtain ⟨z, hz⟩ := hl
      exact ⟨-z, by rw [hneg] at hz; linear_combination -hz⟩)
    refine ⟨(pa.run l k).symm.cast heb rfl, x.symm.cast (hef.trans (hfoot _)) (hfoot l),
      hinj _ _ ?_, fun s s' hss => ?_, fun u h0 h1 => ?_, ?_⟩
    · have hinv : V (Path.Homotopic.Quotient.mk (pa.run l k).symm) =
          (V (Path.Homotopic.Quotient.mk (pa.run l k)))⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← hmul, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans]
        have := hmul (Path.Homotopic.Quotient.refl (pa.base (l + k * sh)))
          (Path.Homotopic.Quotient.refl (pa.base (l + k * sh)))
        rw [Path.Homotopic.Quotient.refl_trans] at this
        exact mul_eq_left.1 this.symm
      refine (hC.trans ?_).trans
        (gauge_eq_of_apply_eq V (pa.run l k).symm ((pa.run l k).symm.cast heb rfl)
          fun s => rfl).symm
      rw [hinv, pa.gauge_run V hmul, arcRun_inv, hneg]
      exact arcRun_congr (A := fun m => V (Path.Homotopic.Quotient.mk (pa.arc m))) hA
        (by
          obtain ⟨z, hz⟩ := hl
          exact ⟨-z, by rw [hneg] at hz; linear_combination -hz⟩) _
    · simp only [Path.cast_coe, Path.symm_apply, comp_apply] at hss
      rcases hx _ _ hss with he | ⟨he, he'⟩ | ⟨he, he'⟩
      · exact Or.inl (unitInterval.symm_bijective.injective he)
      · exact Or.inr (Or.inr ⟨unitInterval.symm_eq_zero.1 he, unitInterval.symm_eq_one.1 he'⟩)
      · exact Or.inr (Or.inl ⟨unitInterval.symm_eq_one.1 he, unitInterval.symm_eq_zero.1 he'⟩)
    · exact hrun.right u h0 h1
    · convert hrun.cast (hef.trans (hfoot _)) (hfoot l) using 1
      ext1
      funext s
      rw [Path.cast_coe]
      refine trans_apply_congr ?_ ?_ s
      · exact trans_apply_congr (fun u => heg u) fun _ => rfl
      · exact fun _ => rfl

end IsBandPushed

end Manifold3.SeifertIsotopy

end
