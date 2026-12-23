/-
Legs made of a fixed start and paths homotopic off the surface.
-/
import Canon.Lemmas.SurfaceKnot.Transport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Homotopies of legs

A leg may be changed by a homotopy, rel end points, of a part that stays off the surface, and by
a change of parameter that keeps the start.  In a half of a window round a point of the surface
all paths with given ends are homotopic off that point.

## Main results

* `SurfaceKnot.Leg.joined_trans_of_homotopic`: changing a part off the surface.
* `SurfaceKnot.Leg.joined_reparam`, `SurfaceKnot.Leg.joined_trans_assoc`: changing the parameter.
* `SurfaceKnot.homotopic_of_half`: paths in one half of a window are homotopic.
-/

noncomputable section

open Set Filter Topology unitInterval

namespace SurfaceKnot

variable {S : Set E4} {R : ℝ}

/-- A path off a set, as a path in the complement. -/
def offPath {x y : E4} (γ : Path x y) (h : ∀ s, γ s ∉ S) :
    Path (⟨x, by simpa using h 0⟩ : ↥Sᶜ) ⟨y, by simpa using h 1⟩ where
  toFun s := ⟨γ s, h s⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

@[simp] theorem coe_offPath {x y : E4} (γ : Path x y) (h : ∀ s, γ s ∉ S) (s : I) :
    (offPath γ h s : E4) = γ s := rfl

/-- The two parts of a concatenation off a set are off it. -/
theorem trans_notMem {x y z : E4} {α : Path x y} {β : Path y z} (hα : ∀ s, α s ∉ S)
    (hβ : ∀ s, β s ∉ S) (s : I) : α.trans β s ∉ S := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hα _, hβ _]

/-- A concatenation of a path that leaves a set at once and one off it leaves the set at once. -/
theorem trans_notMem_of_ne_zero {x y z : E4} {α : Path x y} {β : Path y z}
    (hα : ∀ s, s ≠ 0 → α s ∉ S) (hβ : ∀ s, β s ∉ S) {s : I} (hs : s ≠ 0) :
    α.trans β s ∉ S := by
  rw [Path.trans_apply]
  split_ifs
  · refine hα _ fun h0 => hs (Subtype.ext ?_)
    have h := congrArg Subtype.val h0
    simp at h ⊢
    exact h
  · exact hβ _

/-- Going to the complement commutes with concatenation. -/
theorem offPath_trans {x y z : E4} (α : Path x y) (β : Path y z) (hα : ∀ s, α s ∉ S)
    (hβ : ∀ s, β s ∉ S) :
    offPath (α.trans β) (trans_notMem hα hβ) = (offPath α hα).trans (offPath β hβ) := by
  ext s
  rw [coe_offPath, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

namespace Leg

/-- A leg changed by a homotopy, rel end points, of its second part off the surface. -/
theorem joined_trans_of_homotopic {p x q : E4} (κ : Path p x) (hp : p ∈ S) (hq : R < lastCoord q)
    (hκ : ∀ s, s ≠ 0 → κ s ∉ S) {P Q : Path x q} (hP : ∀ s, P s ∉ S) (hQ : ∀ s, Q s ∉ S)
    (hom : (offPath P hP).Homotopic (offPath Q hQ)) :
    Joined (⟨_, IsLeg.of_parts hp hq hκ hP⟩ : Leg S R) ⟨_, IsLeg.of_parts hp hq hκ hQ⟩ := by
  obtain ⟨H⟩ := hom
  let F : I → Path x q := fun r =>
    { toFun := fun s => (H (r, s) : E4)
      continuous_toFun :=
        continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
      source' := by simp
      target' := by simp }
  have hF : Continuous ↿F := continuous_subtype_val.comp H.continuous
  have hoff : ∀ r s, F r s ∉ S := fun r s => (H (r, s)).2
  have hcont : Continuous fun r => (κ.trans (F r)).toContinuousMap :=
    (⟨fun z : I × I => κ.trans (F z.1) z.2,
      Path.trans_continuous_family (fun _ => κ) (κ.continuous.comp continuous_snd) F hF⟩ :
      C(I × I, E4)).curry.continuous
  refine ⟨{
    toFun := fun r => ⟨_, IsLeg.of_parts hp hq hκ (hoff r)⟩
    continuous_toFun := hcont.subtype_mk _
    source' := Subtype.ext ?_
    target' := Subtype.ext ?_ }⟩
  · exact congrArg (fun γ : Path x q => (κ.trans γ).toContinuousMap)
      (Path.ext (funext fun s => by simp [F]))
  · exact congrArg (fun γ : Path x q => (κ.trans γ).toContinuousMap)
      (Path.ext (funext fun s => by simp [F]))

/-- A change of parameter that keeps the start keeps a leg up to homotopy. -/
theorem joined_reparam {γ : C(I, E4)} (hγ : IsLeg S R γ) (f : C(I, I)) (h0 : f 0 = 0)
    (h1 : f 1 = 1) (hz : ∀ s, f s = 0 → s = 0) :
    ∃ h : IsLeg S R (γ.comp f), Joined (⟨_, h⟩ : Leg S R) ⟨γ, hγ⟩ := by
  let g : C(I × I, I) := ⟨fun z => ⟨(1 - (z.1 : ℝ)) * f z.2 + (z.1 : ℝ) * z.2, by
    have := z.1.2.1; have := z.1.2.2; have := (f z.2).2.1; have := (f z.2).2.2
    have := z.2.2.1; have := z.2.2.2
    constructor <;> nlinarith⟩, by fun_prop⟩
  have hg0 : ∀ r, g (r, 0) = 0 := fun r => Subtype.ext (by simp [g, h0])
  have hg1 : ∀ r, g (r, 1) = 1 := fun r => Subtype.ext (by simp [g, h1])
  have hgz : ∀ r s, s ≠ 0 → g (r, s) ≠ 0 := fun r s hs h => by
    have hf : 0 < (f s : ℝ) := lt_of_le_of_ne (f s).2.1 fun e =>
      hs (hz s (Subtype.ext e.symm))
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => hs (Subtype.ext e.symm)
    have he : (1 - (r : ℝ)) * f s + (r : ℝ) * s = 0 := congrArg Subtype.val h
    rcases r.2.1.eq_or_lt with hr | hr
    · rw [← hr, sub_zero, one_mul, zero_mul, add_zero] at he; linarith
    · nlinarith [mul_pos hr hs', mul_nonneg (sub_nonneg.2 r.2.2) hf.le]
  have hleg : ∀ r, IsLeg S R ((γ.comp g).curry r) := fun r => by
    refine ⟨?_, ?_, fun s hs => hγ.2.2 _ (hgz r s hs)⟩
    · show γ (g (r, 0)) ∈ S
      rw [hg0]; exact hγ.1
    · show R < lastCoord (γ (g (r, 1)))
      rw [hg1]; exact hγ.2.1
  have e0 : (γ.comp g).curry 0 = γ.comp f :=
    ContinuousMap.ext fun s => congrArg γ (Subtype.ext (by simp [g]))
  have e1 : (γ.comp g).curry 1 = γ :=
    ContinuousMap.ext fun s => congrArg γ (Subtype.ext (by simp [g]))
  exact ⟨e0 ▸ hleg 0, ⟨{
    toFun := fun r => ⟨_, hleg r⟩
    continuous_toFun := ((γ.comp g).curry.continuous).subtype_mk _
    source' := Subtype.ext e0
    target' := Subtype.ext e1 }⟩⟩

/-- Legs that differ by the placing of brackets are homotopic. -/
theorem joined_trans_assoc {p x y q : E4} {κ : Path p x} {α : Path x y} {β : Path y q}
    (h : IsLeg S R ((κ.trans α).trans β).toContinuousMap)
    (h' : IsLeg S R (κ.trans (α.trans β)).toContinuousMap) :
    Joined (⟨_, h⟩ : Leg S R) ⟨_, h'⟩ := by
  let f : C(I, I) :=
    ⟨fun s => ⟨Path.Homotopy.transAssocReparamAux s,
      Path.Homotopy.transAssocReparamAux_mem_I s⟩, by fun_prop⟩
  obtain ⟨_, hj⟩ := joined_reparam h' f
    (Subtype.ext (by norm_num [f, Path.Homotopy.transAssocReparamAux]))
    (Subtype.ext (by norm_num [f, Path.Homotopy.transAssocReparamAux])) (fun s hs => by
      have he := congrArg Subtype.val hs
      simp only [f, ContinuousMap.coe_mk, Path.Homotopy.transAssocReparamAux] at he
      refine Subtype.ext ?_
      have := s.2.1
      rw [Set.Icc.coe_zero] at he ⊢
      split_ifs at he <;> linarith)
  have e : ((κ.trans α).trans β).toContinuousMap =
      (κ.trans (α.trans β)).toContinuousMap.comp f := by
    refine ContinuousMap.ext fun s => ?_
    have := DFunLike.congr_fun (Path.Homotopy.trans_assoc_reparam κ α β) s
    exact this
  convert hj using 2

end Leg

/-- The image of a path along a map of the number plane, between given points. -/
def windowPath (g : C(ℝ × ℝ, E4)) {z₀ z₁ : ℝ × ℝ} {x y : E4} (p : Path z₀ z₁) (hx : g z₀ = x)
    (hy : g z₁ = y) : Path x y :=
  (p.map g.continuous).cast hx.symm hy.symm

@[simp] theorem windowPath_apply (g : C(ℝ × ℝ, E4)) {z₀ z₁ : ℝ × ℝ} {x y : E4} (p : Path z₀ z₁)
    (hx : g z₀ = x) (hy : g z₁ = y) (s : I) : windowPath g p hx hy s = g (p s) := rfl

/-- Two paths in one half of the window, both in the region `D` that is convex and contains a
point off the axis of this half, are homotopic off the surface if the window meets the surface at
most in the origin. -/
theorem homotopic_of_half (g : C(ℝ × ℝ, E4)) {D : Set (ℝ × ℝ)} (hD : Convex ℝ D) {v : ℝ} {ς : ℝ}
    (hw : ((0 : ℝ), v) ∈ D) (hv : 0 < ς * v) (hg : ∀ z ∈ D, z ≠ 0 → g z ∉ S)
    {z₀ z₁ : ℝ × ℝ} {x y : E4} {P Q : Path x y} (p q : Path z₀ z₁)
    (hp : ∀ s, p s ∈ D ∧ 0 ≤ ς * (p s).2 ∧ p s ≠ 0)
    (hq : ∀ s, q s ∈ D ∧ 0 ≤ ς * (q s).2 ∧ q s ≠ 0)
    (eP : ∀ s, P s = g (p s)) (eQ : ∀ s, Q s = g (q s))
    (hP : ∀ s, P s ∉ S) (hQ : ∀ s, Q s ∉ S) :
    (offPath P hP).Homotopic (offPath Q hQ) := by
  let lin : I × I → ℝ × ℝ := fun z => (1 - (z.1 : ℝ)) • p z.2 + (z.1 : ℝ) • q z.2
  let c : I × I → ℝ := fun z => (z.1 : ℝ) * (1 - z.1) * ((z.2 : ℝ) * (1 - z.2))
  let F : I × I → ℝ × ℝ := fun z => (1 - c z) • lin z + c z • ((0 : ℝ), v)
  have hc : ∀ z, 0 ≤ c z ∧ c z ≤ 1 := fun z => by
    have := z.1.2.1; have := z.1.2.2; have := z.2.2.1; have := z.2.2.2
    have h1 : 0 ≤ (z.1 : ℝ) * (1 - z.1) := mul_nonneg z.1.2.1 (sub_nonneg.2 z.1.2.2)
    have h2 : 0 ≤ (z.2 : ℝ) * (1 - z.2) := mul_nonneg z.2.2.1 (sub_nonneg.2 z.2.2.2)
    refine ⟨mul_nonneg h1 h2, mul_le_one₀ ?_ h2 ?_⟩ <;> nlinarith
  have hmem : ∀ z, F z ∈ D := fun z => hD (hD (hp _).1 (hq _).1 (by linarith [z.1.2.2]) z.1.2.1
    (by ring)) hw (by linarith [(hc z).2]) (hc z).1 (by ring)
  have hlin : ∀ z, 0 ≤ ς * (lin z).2 := fun z => by
    simp only [lin, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg z.1.2.1 (hq z.2).2.1,
      mul_nonneg (sub_nonneg.2 z.1.2.2) (hp z.2).2.1]
  have hne : ∀ z, F z ≠ 0 := by
    rintro ⟨r, s⟩ h0
    rcases eq_or_lt_of_le (hc (r, s)).1 with h | h
    · simp only [F, ← h, sub_zero, one_smul, zero_smul, add_zero] at h0
      rcases mul_eq_zero.1 h.symm with hr | hs
      · rcases mul_eq_zero.1 hr with hr | hr
        · exact (hp s).2.2 (by simpa [lin, show (r : ℝ) = 0 from hr] using h0)
        · exact (hq s).2.2
            (by simpa [lin, show (r : ℝ) = 1 by linarith [show 1 - (r : ℝ) = 0 from hr]] using h0)
      · have hend : p s = q s := by
          rcases mul_eq_zero.1 hs with hs | hs
          · rw [show s = 0 from Subtype.ext hs]; simp
          · rw [show s = 1 from Subtype.ext
              (show (s : ℝ) = 1 by linarith [show 1 - (s : ℝ) = 0 from hs])]
            simp
        refine (hp s).2.2 ?_
        simpa [lin, ← hend, ← add_smul] using h0
    · have h2 := congrArg (fun w : ℝ × ℝ => ς * w.2) h0
      simp only [F, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero] at h2
      nlinarith [mul_pos h hv, mul_nonneg (sub_nonneg.2 (hc (r, s)).2) (hlin (r, s))]
  refine ⟨{
    toFun := fun z => ⟨g (F z), hg _ (hmem z) (hne z)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun s => Subtype.ext ?_
    map_one_left := fun s => Subtype.ext ?_
    prop' := fun r s hs => Subtype.ext ?_ }⟩
  · show g (F (0, s)) = P s
    rw [eP, show F (0, s) = p s by simp [F, c, lin, Prod.mk_zero_zero]]
  · show g (F (1, s)) = Q s
    rw [eQ, show F (1, s) = q s by simp [F, c, lin, Prod.mk_zero_zero]]
  · show g (F (r, s)) = P s
    rw [eP, show F (r, s) = p s by
      rcases hs with rfl | rfl <;> simp [F, c, lin, ← add_smul, Prod.mk_zero_zero]]

/-- The path along a curve of four-space between two of its parameters. -/
def curvePath (G : C(ℝ, E4)) (h₀ h₁ : ℝ) {x y : E4} (hx : G h₀ = x) (hy : G h₁ = y) : Path x y where
  toFun s := G ((1 - (s : ℝ)) * h₀ + (s : ℝ) * h₁)
  continuous_toFun := by fun_prop
  source' := by simp [hx]
  target' := by simp [hy]

/-- Two paths along a part of a curve off the surface with the same ends are homotopic off it. -/
theorem homotopic_of_curve (G : C(ℝ, E4)) {T : Set ℝ} (hT : Convex ℝ T) (hG : ∀ h ∈ T, G h ∉ S)
    {h₀ h₁ : ℝ} {x y : E4} {P Q : Path x y} (p q : Path h₀ h₁) (hp : ∀ s, p s ∈ T)
    (hq : ∀ s, q s ∈ T) (eP : ∀ s, P s = G (p s)) (eQ : ∀ s, Q s = G (q s))
    (hP : ∀ s, P s ∉ S) (hQ : ∀ s, Q s ∉ S) :
    (offPath P hP).Homotopic (offPath Q hQ) := by
  refine ⟨{
    toFun := fun z => ⟨G ((1 - (z.1 : ℝ)) * p z.2 + (z.1 : ℝ) * q z.2), hG _ ?_⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun s => Subtype.ext (by simp [eP])
    map_one_left := fun s => Subtype.ext (by simp [eQ])
    prop' := fun r s hs => Subtype.ext ?_ }⟩
  · exact hT (hp _) (hq _) (by linarith [z.1.2.2]) z.1.2.1 (by ring)
  · show G ((1 - (r : ℝ)) * p s + (r : ℝ) * q s) = P s
    rw [eP]
    rcases hs with rfl | rfl <;> simp [← add_mul]

end SurfaceKnot
