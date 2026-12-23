/-
Further unknowns and equations that are given by test functions near closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds

/-!
# Test functions near closed orbits

Functions on the cylinders over closed orbits give further unknowns and equations on the product. If
the functions on the cylinders are test functions, then those on the product are so, too.

## Main results

* `SeibergWitten.VortexSurface.isTestField_tubeBorders`: test functions on the product.
* `SeibergWitten.VortexSurface.before_after_eq_zero`: points at which all functions vanish.
-/

open FarFloer.Taubes Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Append

variable {Y : Type*} {b c F F₁ F' : FunctionBorder Y}

/-- The functions of `b` and those of `c`. -/
theorem FunctionBorder.forall_append {p : (ℝ → Y → ℍ[ℝ]) → Prop}
    (hb : (∀ i, p (b.unknown i)) ∧ ∀ i, p (b.equation i))
    (hc : (∀ i, p (c.unknown i)) ∧ ∀ i, p (c.equation i)) :
    (∀ i, p ((b.append c).unknown i)) ∧ ∀ i, p ((b.append c).equation i) := by
  constructor <;> refine fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact (congrArg p (Fin.append_left b.unknown c.unknown i)).mpr (hb.1 i)
  · exact (congrArg p (Fin.append_right b.unknown c.unknown i)).mpr (hc.1 i)
  · exact (congrArg p (Fin.append_left b.equation c.equation i)).mpr (hb.2 i)
  · exact (congrArg p (Fin.append_right b.equation c.equation i)).mpr (hc.2 i)

/-- Where the parts of a system vanish at all times, all its functions vanish. -/
theorem before_after_eq_zero {v : Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {K : Set Y}
    (hχ : ∀ t, ∀ y ∈ K, χ t y = 0) (h : ∀ b ∈ ({F, F₁, F', c} : Set (FunctionBorder Y)),
      (∀ i t, ∀ y ∈ K, b.unknown i t y = 0) ∧ ∀ i t, ∀ y ∈ K, b.equation i t y = 0) (s s' : ℝ) :
    ∀ b ∈ ({(translationBorder v χ).before F F' s s', F₁.after (c.double (-v)) F' s s'} :
      Set (FunctionBorder Y)), (∀ i t, ∀ y ∈ K, b.unknown i t y = 0) ∧
        ∀ i t, ∀ y ∈ K, b.equation i t y = 0 := by
  let p (b : FunctionBorder Y) : Prop :=
    (∀ i t, ∀ y ∈ K, b.unknown i t y = 0) ∧ ∀ i t, ∀ y ∈ K, b.equation i t y = 0
  have ha {b c : FunctionBorder Y} (hb : p b) (hc : p c) : p (b.append c) :=
    FunctionBorder.forall_append (p := fun f => ∀ t, ∀ y ∈ K, f t y = 0) hb hc
  have hm {b : FunctionBorder Y} (h : p b) (a : ℝ) : p (b.move a) :=
    ⟨fun i t => h.1 i (t - a), fun i t => h.2 i (t - a)⟩
  have hd {f : ℝ → Y → ℍ[ℝ]} (h : ∀ t, ∀ y ∈ K, f t y = 0) (i : Fin 2) (t : ℝ) (y : Y)
      (hy : y ∈ K) : (if i = 0 then f t y else f t y * imQ (-v y)) = 0 := by
    rw [h t y hy, zero_mul, ite_self]
  have hF : p F := h F (by simp)
  have hF₁ : p F₁ := h F₁ (by simp)
  have hF' : p F' := h F' (by simp)
  have hc : p c := h c (by simp)
  rintro b (rfl | rfl)
  · exact ha (ha ⟨fun i => i.elim0, fun _ t y hy =>
      (congrArg (· • imQ (v y)) (hχ t y hy)).trans (zero_smul _ _)⟩ (hm hF _)) (hm hF' _)
  · exact ha (ha (hm hF₁ _) ⟨fun i => hd (hc.1 _) _, fun i => hd (hc.2 _) _⟩) (hm hF' _)

end Append

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}
  {f f' : ι → ValueBorder (ℝ × ℝ)} {l : List ι}

theorem even_tubeBorders (hf : ∀ i ∈ l, Even (f i).m) : Even (tubeBorders T f l).m :=
  List.foldlRecOn (motive := fun b : FunctionBorder Y => Even b.m) l _ Even.zero
    fun _ hb i hi => hb.add (hf i hi)

/-- If there are together as many unknowns as equations at each orbit, then this holds for all. -/
theorem tubeBorders_add_eq (hf : ∀ i ∈ l, (f i).n + (f' i).n = (f i).m + (f' i).m) :
    (tubeBorders T f l).n + (tubeBorders T f' l).n =
      (tubeBorders T f l).m + (tubeBorders T f' l).m :=
  List.foldl_rel (r := fun b b' : FunctionBorder Y => b.n + b'.n = b.m + b'.m) rfl
    fun i hi b b' hb => by
      have h1 := hf i hi
      change b.n + (f i).n + (b'.n + (f' i).n) = b.m + (f i).m + (b'.m + (f' i).m)
      omega

/-- **Test functions at closed orbits** give test functions on the product. -/
theorem isTestField_tubeBorders [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Ω : Set (ℝ × Y)}
    (hf : ∀ i ∈ l, (f i).IsTest ∧ univ ×ˢ (T i).image (T i).radius ⊆ Ω) :
    (∀ i, IsTestField Ω ((tubeBorders T f l).unknown i)) ∧
      ∀ i, IsTestField Ω ((tubeBorders T f l).equation i) := by
  have h1 {i : ι} (hi : i ∈ l) (n : ℕ) {g : ℝ × ℝ → ℂ}
      (hg : g ∈ range (f i).unknown ∪ range (f i).equation) : IsTestField Ω (tubeFunction (T i)
        fun p => (((T i).period ^ n : ℝ) : ℂ)⁻¹ * g (p.1 / (T i).period, p.2 / (T i).period)) := by
    obtain ⟨hg1, hg2, r, hr⟩ := (hf i hi).1 g hg
    have h0 := (T i).period_pos
    obtain ⟨h1, h2, h3⟩ := isTestField_tubeFunction he (T i) (g := fun p =>
      (((T i).period ^ n : ℝ) : ℂ)⁻¹ * g (p.1 / (T i).period, p.2 / (T i).period))
      (contDiff_const.mul (hg1.comp ((contDiff_fst.div_const _).prodMk (contDiff_snd.div_const _))))
      (fun s t => by simp only [add_div, div_self h0.ne', hg2])
      ⟨r * (T i).period, fun s t hs => by
        rw [hr _ _ (by rwa [abs_div, abs_of_pos h0, le_div_iff₀ h0]), mul_zero]⟩
    exact ⟨h1, h2, h3.trans (hf i hi).2⟩
  exact List.foldlRecOn (motive := fun b : FunctionBorder Y =>
    (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i)) l _
      ⟨fun i => i.elim0, fun i => i.elim0⟩ fun b hb i hi => FunctionBorder.forall_append hb
        ⟨fun j => h1 hi 1 (.inl ⟨j, rfl⟩), fun j => h1 hi 2 (.inr ⟨j, rfl⟩)⟩

end SeibergWitten.VortexSurface
