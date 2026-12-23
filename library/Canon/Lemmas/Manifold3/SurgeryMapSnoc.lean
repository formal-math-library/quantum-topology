/-
A surgery on the image of a component of a link, after the surgery on the other components, is the
surgery on the whole link.
-/
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Two surgeries in a row

If `g` is a surgery map along the components of a link other than the last, and `g₂` is a surgery
map along a tube which is the image under `g` of the solid torus of the last component, then
`g₂ ∘ g` is a surgery map along the whole link.

## Main results

* `Manifold3.IsSurgeryMap.snoc`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {oP : Manifold.Orientation (𝓡 3) P} {n : ℕ} {L : Knot.Link (𝓡 3) Y (n + 1)} {T : Knot.Tube L}
  {T₀ : Knot.Tube (L.sublink Fin.castSuccEmb)} {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K}
  {p q : Fin n → ℤ} {a b : Fin 1 → ℤ} {g : Y → M} {g₂ : M → P}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points off a link are off the link of its components other than the last. -/
theorem mem_complement_init {x : Y} (hx : x ∈ L.complement) :
    x ∈ (L.sublink Fin.castSuccEmb).complement := by
  rw [Knot.Link.mem_complement] at hx ⊢
  exact fun i t => hx _ t

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The solid torus of the last component lies off the other components. -/
theorem tube_last_mem_complement_init (T : Knot.Tube L) (z : ℝ × ℂ) :
    T (Fin.last n) z ∈ (L.sublink Fin.castSuccEmb).complement :=
  mem_complement_sublink T Fin.castSucc_ne_last z

omit [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A new solid torus avoids the image of the solid torus of the last component. -/
theorem ne_apply_tube_last (hT₀ : ∀ i x, T₀ i x = T i.castSucc x)
    (hgi : InjOn g ((L.sublink Fin.castSuccEmb).complement : Set Y))
    {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}
    (hglue : ∀ (i : Fin n) (y : (L.sublink Fin.castSuccEmb).complement) (t u θ : ℝ),
      (y : Y) = T₀ i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      g y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hcore : ∀ (i : Fin n) (t : ℝ),
      h i (t, 0) ∉ range (fun y : (L.sublink Fin.castSuccEmb).complement => g y))
    (i : Fin n) (z : ℝ × ℂ) (x : ℝ × ℂ) : h i z ≠ g (T (Fin.last n) x) := by
  obtain ⟨t, w⟩ := z
  intro e
  rcases eq_or_ne w 0 with rfl | hw
  · exact hcore i t ⟨⟨_, tube_last_mem_complement_init T x⟩, e.symm⟩
  · have hy := T₀.mem_complement i ((q i : ℝ) * w.arg + (s i : ℝ) * t)
      (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
        (((p i : ℝ) * w.arg + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I))
    have e1 := hglue i ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
    have hexp : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
        Complex.norm_mul_exp_arg_mul_I]
    rw [hexp] at e1
    have e2 := hgi hy (tube_last_mem_complement_init T x) (e1.trans e)
    rw [hT₀] at e2
    exact Fin.castSucc_ne_last i (T.injective (t := x.1) (w' := x.2) e2).1

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M] in
/-- A map which is injective off the first components sends the points off the link to points off
the image of the last component. -/
theorem mem_complement_of_mem (hgi : InjOn g ((L.sublink Fin.castSuccEmb).complement : Set Y))
    (hU : ∀ x, U 0 x = g (T (Fin.last n) x)) {y : Y} (hy : y ∈ L.complement) :
    g y ∈ K.complement := by
  rw [Knot.Link.mem_complement]
  intro c t e
  obtain rfl := Subsingleton.elim c 0
  rw [← U.core, hU] at e
  exact (Knot.Link.mem_complement L y).1 hy _ t ((T.core _ t).symm.trans
    (hgi (tube_last_mem_complement_init T _) (mem_complement_init hy) e))

/-- **Two surgeries in a row.**  A surgery along the components other than the last followed by a
surgery along the image of the solid torus of the last component is a surgery along the whole
link. -/
theorem IsSurgeryMap.snoc (hg : IsSurgeryMap oY T₀ p q oM g) (hT : T.PreservesOrientation oY)
    (hT₀ : ∀ i x, T₀ i x = T i.castSucc x) (hU : ∀ x, U 0 x = g (T (Fin.last n) x))
    (hg₂ : IsSurgeryMap oM U a b oP g₂) :
    IsSurgeryMap oY T (Fin.snoc p (a 0)) (Fin.snoc q (b 0)) oP (g₂ ∘ g) := by
  have hsm := fun {x} (hx : x ∈ (L.sublink Fin.castSuccEmb).complement) =>
    hg.contMDiffAt_preservesAt hx
  have hsm₂ := fun {x} (hx : x ∈ K.complement) => hg₂.contMDiffAt_preservesAt hx
  have hgi := hg.injOn
  have hgi₂ := hg₂.injOn
  obtain ⟨-, -, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  obtain ⟨hP, -, h₂, r₂, s₂, -, -, -, hhs₂, hho₂, hcov₂, hdet₂, hglue₂, hinj₂, hcore₂⟩ := hg₂
  have hK : ∀ t, K 0 t = g (L (Fin.last n) t) := fun t => by rw [← U.core, hU, T.core]
  -- the point of a solid torus off its core
  have hexp : ∀ w : ℂ, w ≠ 0 →
      Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := fun w hw => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
      Complex.norm_mul_exp_arg_mul_I]
  have hsep := ne_apply_tube_last (T := T) hT₀ hgi hglue hcore
  have hmemK : ∀ i z, h i z ∈ K.complement := fun i z => by
    rw [Knot.Link.mem_complement]
    intro c t e
    obtain rfl := Subsingleton.elim c 0
    rw [hK, ← T.core] at e
    exact hsep i z _ e.symm
  have hgmem : ∀ x ∈ L.complement, g x ∈ K.complement := fun x hx =>
    mem_complement_of_mem hgi hU hx
  obtain ⟨hemb, hgs, hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oP)
    (U := L.complement) (f := g₂ ∘ g)
    (fun x hx => (hsm₂ (hgmem x hx)).1.comp x (hsm (mem_complement_init hx)).1)
    (fun x hx => (hsm₂ (hgmem x hx)).2.comp (hsm (mem_complement_init hx)).2
      ((hsm₂ (hgmem x hx)).1.mdifferentiableAt (by simp))
      ((hsm (mem_complement_init hx)).1.mdifferentiableAt (by simp)))
    (fun x hx y hy e => hgi (mem_complement_init hx) (mem_complement_init hy)
      (hgi₂ (hgmem x hx) (hgmem y hy) e))
  refine ⟨hP, hT, Fin.snoc (fun i => g₂ ∘ h i) (h₂ 0), Fin.snoc r (r₂ 0), Fin.snoc s (s₂ 0),
    hemb, hgs, hor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact hhs₂ 0
    · rw [Fin.snoc_castSucc]
      exact fun z => (hsm₂ (hmemK i z)).1.comp z (hhs i z)
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact hho₂ 0
    · rw [Fin.snoc_castSucc]
      exact fun z => (hsm₂ (hmemK i z)).2.comp (hho i z)
        ((hsm₂ (hmemK i z)).1.mdifferentiableAt (by simp))
        ((hhs i).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov₂ ▸ mem_univ x : x ∈ _) with ⟨⟨m, hm⟩, rfl⟩ | hx
    · rcases (hcov ▸ mem_univ m : m ∈ _) with ⟨⟨y, hy⟩, rfl⟩ | hy
      · refine Or.inl ⟨⟨y, ?_⟩, rfl⟩
        rw [Knot.Link.mem_complement]
        refine Fin.lastCases (fun t e => ?_) fun i t e => ?_
        · exact (Knot.Link.mem_complement K _).1 hm 0 t (by rw [hK, e])
        · exact (Knot.Link.mem_complement _ y).1 hy i t e
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨i.castSucc, z, by simp⟩)
    · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hx
      obtain rfl := Subsingleton.elim c 0
      exact Or.inr (mem_iUnion.2 ⟨Fin.last n, z, by simp⟩)
  · refine Fin.lastCases ?_ fun i => ?_
    · simpa using hdet₂ 0
    · simpa using hdet i
  · refine Fin.lastCases (fun y t u θ hy => ?_) fun i y t u θ hy => ?_
    · simp only [Fin.snoc_last] at hy ⊢
      refine hglue₂ 0 ⟨g y, hgmem y y.2⟩ t u θ ?_
      rw [hU, ← hy]
    · simp only [Fin.snoc_castSucc] at hy ⊢
      exact congrArg g₂ (hglue i ⟨y, mem_complement_init y.2⟩ t u θ (by rw [hT₀, ← hy]))
  · have hmix : ∀ i z t w, g₂ (h i z) ≠ h₂ 0 (t, w) := by
      intro i z t w e
      rcases eq_or_ne w 0 with rfl | hw
      · exact hcore₂ 0 t ⟨⟨_, hmemK i z⟩, e⟩
      · have hy := U.mem_complement 0 ((b 0 : ℝ) * w.arg + (s₂ 0 : ℝ) * t)
          (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
            (((a 0 : ℝ) * w.arg + (r₂ 0 : ℝ) * t : ℝ) : ℂ) * Complex.I))
        have e1 := hglue₂ 0 ⟨_, hy⟩ t (Real.log ‖w‖) w.arg rfl
        rw [hexp w hw] at e1
        have e2 := hgi₂ (hmemK i z) hy (e.trans e1.symm)
        rw [hU] at e2
        exact hsep i z _ e2
    intro i j t t' w w' e
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at e
    · exact ⟨rfl, (hinj₂ _ _ _ _ _ _ e).2⟩
    · exact absurd e.symm (hmix _ _ _ _)
    · exact absurd e (hmix _ _ _ _)
    · obtain ⟨h1, h2⟩ := hinj _ _ _ _ _ _ (hgi₂ (hmemK _ _) (hmemK _ _) e)
      exact ⟨congrArg _ h1, h2⟩
  · refine Fin.lastCases (fun t => ?_) fun i t => ?_
    · rw [Fin.snoc_last]
      rintro ⟨y, e⟩
      exact hcore₂ 0 t ⟨⟨_, hgmem y y.2⟩, e⟩
    · rw [Fin.snoc_castSucc]
      rintro ⟨y, e⟩
      exact hcore i t ⟨⟨y, mem_complement_init y.2⟩, hgi₂ (hgmem y y.2) (hmemK i _) e⟩

end Manifold3
