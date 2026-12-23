/-
The Roger–Yang map to functions from the values of links at the points of decorated space.
-/
import Canon.Skein.RogerYang.Simple
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# The Roger–Yang map from pointwise values

Values of links at every single point of decorated space, with the four relations, assemble to
one map of the skein module to functions.  Smoothness needs no continuity of the values: on a
spanning set of crossingless links they are generalized traces.

## Main results

* `Skein.RogerYang.exists_map_of_pointValues`: the map, multiplicative, with the values of
  crossingless links.
* `Skein.RogerYang.isSmooth_horocycleCharacter`: the character of the coefficients is smooth
  when horocycle lengths are.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {V : Set Sbar}
  {R : Type*} [CommRing R] {s : Rˣ} {u : V → Rˣ}

/-- **The map from pointwise values.** -/
theorem exists_map_of_pointValues (χ : R →+* (DecoratedSpace ι → ℂ)) (hs : χ s = 1)
    (hW : ∀ x : DecoratedSpace ι, ∃ W : Link V → ℂ,
      (∀ L L' : Link V, L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : V) (Lp Ll Lr : Link V), IsPunctureTriple o v.1 Lp Ll Lr →
        χ (u v) x * W Lp = W Ll + W Lr) ∧
      (∀ L L' : Link V, IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : V) (L L' : Link V), IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β : Link V, W (α.stack β) = W α * W β) ∧ W (Link.empty V) = 1 ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ)
        (w : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless k w → W L = classicalValue x k w) :
    ∃ Φ : SkeinModule o R s u →+ DecoratedSpace ι → ℂ,
      (∀ r a, Φ (r • a) = χ r * Φ a) ∧
      (∀ mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u,
        (∀ α β : Link V, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
          SkeinModule.mk o R s u (α.stack β)) → ∀ a b, Φ (mul a b) = Φ a * Φ b) ∧
      Φ (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
          ∀ x, Φ (SkeinModule.mk o R s u L) x = classicalValue x k w := by
  choose W hiso hcross hpunct htriv hloop hstack hempty hval using hW
  obtain ⟨Φ, hΦ, hΦW⟩ := exists_addMonoidHom_of_linkValue o χ hs (fun L x => W x L)
    (fun L L' h => funext fun x => hiso x L L' h)
    (fun Lp LA LB h => funext fun x => hcross x Lp LA LB h)
    (fun v Lp Ll Lr h => funext fun x => hpunct x v Lp Ll Lr h)
    (fun L L' h => funext fun x => htriv x L L' h)
    (fun v L L' h => funext fun x => hloop x v L L' h) (u := u)
  refine ⟨Φ, hΦ, map_mul_of_stack hΦ fun α β => ?_, ?_, fun L p q k w h x => ?_⟩
  · rw [hΦW, hΦW, hΦW]
    exact funext fun x => hstack x α β
  · rw [hΦW]
    exact funext fun x => hempty x
  · rw [hΦW]
    exact hval x L p q k w h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A character of the coefficients that reads the puncture variables as the horocycle lengths
has smooth values when the horocycle lengths are smooth. -/
theorem isSmooth_horocycleCharacter {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {k : Type*}
    [CommRing k] {χ : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ) →+* (DecoratedSpace ι → ℂ)}
    {ε : k → ℂ} (hχ : ∀ c x, χ (AddMonoidAlgebra.single 0 c) x = ε c)
    (hχv : ∀ (v : ↥(range ι)ᶜ) x, χ (AddMonoidAlgebra.single (Finsupp.single v 1) 1) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ))
    (hh : ∀ v : ↥(range ι)ᶜ, DecoratedSpace.IsSmooth
      fun x : DecoratedSpace ι => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ))
    (r : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) : DecoratedSpace.IsSmooth (χ r) := by
  intro F E hE T
  obtain ⟨-, -, -, Ψ, hΨ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
  let A : Subalgebra ℂ (DecoratedSpace ι → ℂ) :=
    { carrier := {f | ∃ G : (E → ℝ) → ℂ, ContDiffOn ℝ ∞ G {y | ∀ e, 0 < y e} ∧
        ∀ x, f x = G fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)}
      add_mem' := fun {f f'} ⟨G, hG, eG⟩ ⟨H, hH, eH⟩ =>
        ⟨G + H, hG.add hH, fun x => by simp [eG x, eH x]⟩
      mul_mem' := fun {f f'} ⟨G, hG, eG⟩ ⟨H, hH, eH⟩ =>
        ⟨G * H, hG.mul hH, fun x => by simp [eG x, eH x]⟩
      algebraMap_mem' := fun z => ⟨fun _ => z, contDiffOn_const, fun _ => rfl⟩ }
  suffices χ r ∈ A from this
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact A.zero_mem
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | single m c =>
    rw [show AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1 by simp, map_mul]
    refine A.mul_mem ⟨fun _ => ε c, contDiffOn_const, fun x => hχ c x⟩ ?_
    have hgen : ∀ (v : ↥(range ι)ᶜ) (z : ℤ),
        χ (AddMonoidAlgebra.single (Finsupp.single v z) (1 : k)) ∈ A := fun v z => by
      obtain ⟨G, hG, eG⟩ := hh v F E T
      simp only at eG
      have hne : ∀ y : E → ℝ, (∀ e, 0 < y e) → G y ≠ 0 := fun y hy h0 => by
        have e1 : (fun e => Real.exp (DecoratedSpace.signedLength
            (Ψ.symm fun e => ⟨y e, hy e⟩) (T.edgeSet e) / 2)) = y := by
          funext e
          rw [← hΨ, Homeomorph.apply_symm_apply]
        have h1 := eG (Ψ.symm fun e => ⟨y e, hy e⟩)
        rw [e1, h0, Complex.ofReal_eq_zero] at h1
        exact (DecoratedSpace.horocycleLength _ _).2.ne' h1
      have hone : χ (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : k)) ∈ A :=
        ⟨G, hG, fun x => (hχv v x).trans (eG x)⟩
      have hinv : χ (AddMonoidAlgebra.single (Finsupp.single v (-1)) (1 : k)) ∈ A := by
        refine ⟨fun y => (G y)⁻¹, hG.inv fun y hy => hne y hy, fun x => ?_⟩
        have e := congr_fun (map_mul χ (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : k))
          (AddMonoidAlgebra.single (Finsupp.single v (-1)) 1)) x
        rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, mul_one, ← AddMonoidAlgebra.one_def, map_one, Pi.one_apply,
          Pi.mul_apply, hχv, eG] at e
        exact (inv_eq_of_mul_eq_one_right e.symm).symm
      induction z using Int.induction_on with
      | zero => simp [← AddMonoidAlgebra.one_def, A.one_mem]
      | succ n hn => simpa [Finsupp.single_add, ← map_mul] using A.mul_mem hn hone
      | pred n hn =>
        simpa [Finsupp.single_add, sub_eq_add_neg, ← map_mul] using A.mul_mem hn hinv
    induction m using Finsupp.induction with
    | zero => simp [← AddMonoidAlgebra.one_def, A.one_mem]
    | single_add v z m _ _ hm => simpa [← map_mul] using A.mul_mem (hgen v z) hm

end Skein.RogerYang
