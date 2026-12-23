/-
The column of the crossing picture is regular.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Tangle.CarrierJets
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.GraphDiagram

/-!
# The crossing picture has a regular column

A framed tangle which is the crossing over the square of half side `5/2` of a picture chart has
a regular column (`Skein.Bigon.IsPictureOn.isRegularColumn`).  The points of the tangle in the
column are the images of the points `(∓ζ, ±hill ζ, ζ)` of the two branches of the crossing
(`Skein.Bigon.IsPictureOn.exists_eq_pictureChart`), which gives the clauses on points, the first
coordinate of the chart being injective.  The two branches are curves inside the tangle whose
velocities climb with the speed `κ`, and the velocity of a tangle at a point is a multiple of
the velocity of any curve which runs inside the tangle on one side of the point
(`TangleB.snd_snd_ne_zero_of_hasDerivWithinAt`): no velocity of the tangle in the column is
horizontal.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A curve which stays in a tangle on a set which determines derivatives at `t₀`, and whose
derivative within this set at `t₀` is not horizontal: the velocity of the tangle at the point
of the curve is not horizontal. -/
theorem snd_snd_ne_zero_of_hasDerivWithinAt (T : TangleB a c) {β : ℝ → ℝ × ℝ × ℝ}
    {w : ℝ × ℝ × ℝ} {S : Set ℝ} {t₀ : ℝ} (hβ : HasDerivWithinAt β w S t₀)
    (hS : UniqueDiffWithinAt ℝ S t₀) (ht₀ : t₀ ∈ S) (hmem : ∀ t ∈ S, β t ∈ T.carrier)
    (hw : w.2.2 ≠ 0) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (e : j.1 = β t₀) :
    j.2.2.2 ≠ 0 := by
  obtain ⟨l, v, hv, hl⟩ := T.exists_mem_jets_of_hasDerivWithinAt hβ hS (hmem t₀ ht₀)
    (eventually_nhdsWithin_of_forall hmem)
  have hjv : j.2 = v := snd_eq_of_mem_jets hj hv e
  intro h0
  apply hw
  rw [hl, ← hjv]
  show l * j.2.2.2 = 0
  rw [h0, mul_zero]

end TangleB

namespace Skein.Bigon

variable {a c : ℕ} {f g : ℝ → ℝ} {Z₀ κ ρ : ℝ} {B : FramedTangleB a c}

/-- The points of a picture over a square are points of the tangle. -/
theorem IsPictureOn.pictureChart_mem_carrier {P : Set (ℝ × ℝ × ℝ)}
    (h : IsPictureOn f g Z₀ κ ρ P B) {q : ℝ × ℝ × ℝ} (hq : q ∈ P) (h1 : |q.1| ≤ ρ)
    (h2 : |q.2.2| ≤ ρ) : pictureChart f g Z₀ κ q ∈ B.toTangleB.carrier := by
  obtain ⟨l, -, hl⟩ := h.1 q hq h1 h2
  exact B.fst_mem_carrier_of_mem_framing hl

/-- The points in the column of a framed tangle which is the crossing over a square of a chart
are the images of the points `(-ζ, hill ζ, ζ)` and `(ζ, -hill ζ, ζ)` of the two branches. -/
theorem IsPictureOn.exists_eq_pictureChart (hκ : 0 < κ)
    (h : IsPictureOn f g Z₀ κ ρ crossCore B) {p : ℝ × ℝ × ℝ} (hp : p ∈ B.toTangleB.carrier)
    (hpc : p ∈ pictureColumn f Z₀ κ ρ) :
    ∃ ζ : ℝ, |ζ| ≤ ρ ∧ (p = pictureChart f g Z₀ κ (-ζ, hill ζ, ζ) ∨
      p = pictureChart f g Z₀ κ (ζ, -hill ζ, ζ)) := by
  obtain ⟨ν, hν⟩ := B.mem_carrier_iff_exists_mem_framing.1 hp
  obtain ⟨q, hq, e, -⟩ := h.2 (p, ν) hν hpc
  have e : p = pictureChart f g Z₀ κ q := e
  obtain ⟨ξ, ζ, -, hζ, -, e2⟩ := hpc
  have hqζ : q.2.2 = ζ := by
    have h1 : p.2.2 = Z₀ + κ * q.2.2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
    have h2 : κ * q.2.2 = κ * ζ := by linarith only [h1, e2]
    exact mul_left_cancel₀ hκ.ne' h2
  refine ⟨ζ, hζ, ?_⟩
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [e, ← hqζ]
    exact congrArg _ (Prod.ext h1 (Prod.ext h2 rfl))
  · right
    rw [e, ← hqζ]
    exact congrArg _ (Prod.ext h1 (Prod.ext h2 rfl))

/-- The points in the column of a framed tangle which is the crossing over a square of a chart
lie as far from the centre across the box as along it. -/
theorem IsPictureOn.mem_pictureColumn_of_abs_le (hκ : 0 < κ)
    (h : IsPictureOn f g Z₀ κ ρ crossCore B) {p : ℝ × ℝ × ℝ} (hp : p ∈ B.toTangleB.carrier)
    (hpc : p ∈ pictureColumn f Z₀ κ ρ) {r : ℝ} (hr : |p.2.2 - Z₀| ≤ κ * r) :
    p ∈ pictureColumn f Z₀ κ r := by
  obtain ⟨ζ, -, e⟩ := h.exists_eq_pictureChart hκ hp hpc
  have hz : p.2.2 = Z₀ + κ * ζ := by
    rcases e with e | e <;> rw [e] <;> rfl
  have hζ : |ζ| ≤ r := by
    rw [hz, add_sub_cancel_left, abs_mul, abs_of_pos hκ] at hr
    exact le_of_mul_le_mul_left hr hκ
  rcases e with e | e
  · exact ⟨-ζ, ζ, by rwa [abs_neg], hζ, by rw [e]; rfl, hz⟩
  · exact ⟨ζ, ζ, hζ, hζ, by rw [e]; rfl, hz⟩

/-- A framed tangle which is the crossing over the square of half side `5/2` of a
picture chart has a regular column. -/
theorem IsPictureOn.isRegularColumn (hc : IsPictureChart B.width B.height f g Z₀ κ)
    (h : IsPictureOn f g Z₀ κ (5 / 2) crossCore B) : IsRegularColumn f Z₀ κ B := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hfd : Differentiable ℝ f := hc.1.differentiable (by simp)
  have hgd : Differentiable ℝ g := hc.2.1.differentiable (by simp)
  have hhill : Differentiable ℝ hill := contDiff_hill.differentiable (by simp)
  have hS : ∀ ζ ∈ Icc (-(5 / 2) : ℝ) (5 / 2), UniqueDiffWithinAt ℝ (Icc (-(5 / 2) : ℝ) (5 / 2)) ζ :=
    uniqueDiffOn_Icc (by norm_num)
  have hz : ∀ ζ : ℝ, HasDerivAt (fun t : ℝ => Z₀ + κ * t) κ ζ := fun ζ => by
    simpa using ((hasDerivAt_id ζ).const_mul κ).const_add Z₀
  refine ⟨fun j hj hjc _ => ?_, fun p hp q hq hpc hpz hqp hne hx => ?_,
    fun p hp hpc hpz => h.mem_pictureColumn_of_abs_le hκ hp hpc (by linarith only [hpz]),
    fun p hp hpc hpz => h.mem_pictureColumn_of_abs_le hκ hp hpc (by linarith only [hpz])⟩
  · -- the velocities: the two branches climb
    have hjp : j.1 ∈ B.toTangleB.carrier := by
      rw [TangleB.carrier_eq_image_jets]
      exact ⟨j, hj, rfl⟩
    obtain ⟨ζ, hζ, e⟩ := h.exists_eq_pictureChart hκ hjp hjc
    have hζS : ζ ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := abs_le.1 hζ
    rcases e with e | e
    · have hβ : HasDerivAt (fun t : ℝ => pictureChart f g Z₀ κ (-t, hill t, t))
          (deriv (fun t : ℝ => f (-t)) ζ, deriv (fun t : ℝ => g (hill t)) ζ, κ) ζ :=
        (hfd.comp differentiable_neg ζ).hasDerivAt.prodMk
          (((hgd.comp hhill) ζ).hasDerivAt.prodMk (hz ζ))
      exact B.toTangleB.snd_snd_ne_zero_of_hasDerivWithinAt hβ.hasDerivWithinAt (hS ζ hζS) hζS
        (fun t ht => h.pictureChart_mem_carrier (Or.inl ⟨rfl, rfl⟩)
          (by rw [abs_neg]; exact abs_le.2 ht) (abs_le.2 ht)) hκ.ne' hj e
    · have hβ : HasDerivAt (fun t : ℝ => pictureChart f g Z₀ κ (t, -hill t, t))
          (deriv f ζ, deriv (fun t : ℝ => g (-hill t)) ζ, κ) ζ :=
        (hfd ζ).hasDerivAt.prodMk (((hgd.comp hhill.neg) ζ).hasDerivAt.prodMk (hz ζ))
      exact B.toTangleB.snd_snd_ne_zero_of_hasDerivWithinAt hβ.hasDerivWithinAt (hS ζ hζS) hζS
        (fun t ht => h.pictureChart_mem_carrier (Or.inr ⟨rfl, rfl⟩) (abs_le.2 ht) (abs_le.2 ht))
        hκ.ne' hj e
  · -- two points at one height have different first coordinates
    have hqc : q ∈ pictureColumn f Z₀ κ (5 / 2) := by
      rw [mem_pictureColumn_iff hκ] at hpc ⊢
      rw [hqp, ← hx]
      exact hpc
    obtain ⟨ζ, -, e⟩ := h.exists_eq_pictureChart hκ hp hpc
    obtain ⟨ζ', -, e'⟩ := h.exists_eq_pictureChart hκ hq hqc
    have hpζ : p.2.2 = Z₀ + κ * ζ := by
      rcases e with e | e <;> rw [e] <;> rfl
    have hqζ : q.2.2 = Z₀ + κ * ζ' := by
      rcases e' with e' | e' <;> rw [e'] <;> rfl
    have hζζ : ζ' = ζ := mul_left_cancel₀ hκ.ne' (by linarith only [hpζ, hqζ, hqp])
    subst hζζ
    have hζ0 : ζ' ≠ 0 := by
      rintro rfl
      rw [hpζ, mul_zero, add_zero, sub_self, abs_zero] at hpz
      linarith only [hpz, hκ]
    have hinj := hc.strictMono.injective
    rcases e with e | e <;> rcases e' with e' | e'
    · exact hne (e.trans e'.symm)
    · have h1 : f (-ζ') = f ζ' := by
        have h2 : p.1 = f (-ζ') := by rw [e]; rfl
        have h3 : q.1 = f ζ' := by rw [e']; rfl
        rw [← h2, ← h3, hx]
      exact hζ0 (by linarith only [hinj h1])
    · have h1 : f ζ' = f (-ζ') := by
        have h2 : p.1 = f ζ' := by rw [e]; rfl
        have h3 : q.1 = f (-ζ') := by rw [e']; rfl
        rw [← h2, ← h3, hx]
      exact hζ0 (by linarith only [hinj h1])
    · exact hne (e.trans e'.symm)

end Skein.Bigon
