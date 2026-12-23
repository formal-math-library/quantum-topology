/-
Torsion is killed by the classical map when the even part has none.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Independence.Loops
import Canon.Skein.RogerYang.Simple

/-!
# From the even part to all links

Multiplication by one link moves the links of its parity to the even ones.  So if the projection
to the even links has an image without torsion, a multiplicative map that does not vanish on the
members of a spanning set kills all torsion.  The values of the crossingless essential links
vanish nowhere.

## Main results

* `Skein.RogerYang.classicalValue_ne_zero`: essential values are nonzero.
* `Skein.RogerYang.Quantum.map_eq_zero_of_even`: torsion goes to zero.
* `Skein.RogerYang.Quantum.map_eq_zero_of_pow_smul_eq_zero`: the same for the classical map.
-/

open scoped Manifold ContDiff
open Set Topology Teichmuller

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The values of a crossingless link without inessential components vanish nowhere. -/
theorem classicalValue_ne_zero {U : Type*} [TopologicalSpace U] {ι : U → Sbar}
    (hι : IsEmbedding ι) {L : Link (range ι)ᶜ} {p q : ℕ} {c : Fin p → ℝ × ℝ → Sbar × ℝ}
    {a : Fin q → ℝ × ℝ → Sbar × ℝ} (hL : L.IsCrossingless c a) (he : IsEssentialParam L c a)
    (x : DecoratedSpace ι) : classicalValue x c a ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
  · have hmem : ∀ s, (c i (s, 0)).1 ∈ range ι := fun s => not_not.1 (hL.core_notMem i s)
    obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, U), ∀ s,
        ι (γ (Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1 := by
      choose f hf using hmem
      have hfc : Continuous f := hι.continuous_iff.2
        (((funext hf : ι ∘ f = fun s => (c i (s, 0)).1)) ▸ (hL.contMDiff_core i).continuous)
      have hper : Function.Periodic f 1 := fun s => hι.injective (by
        rw [hf, hf]
        exact hL.periodic_core i s)
      have hl : Continuous hper.lift := continuous_coinduced_dom.2 hfc
      refine ⟨⟨fun z => hper.lift ((AddCircle.homeomorphCircle one_ne_zero).symm z),
        hl.comp (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous⟩,
        fun s => ?_⟩
      have e : Circle.exp (2 * Real.pi * s) =
          AddCircle.homeomorphCircle one_ne_zero (s : AddCircle (1 : ℝ)) := by
        rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
      simp only [ContinuousMap.coe_mk, e, Homeomorph.symm_apply_apply, Function.Periodic.lift_coe,
        hf]
    rw [loopValue_eq_cosh hι.injective hγ (he.2.2 i) x, Complex.ofReal_ne_zero]
    positivity
  · rw [arcValue, if_pos (he.isIdealArc hι j), Complex.ofReal_ne_zero]
    positivity

namespace Quantum

variable {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {s : Rˣ}
  {u : V → Rˣ} {G : Type*} [AddCommGroup G] {X : Type*}

open scoped _root_.Classical in
/-- **Torsion is killed.**  Let `par` be additive with values in a group of exponent two and let
`P` keep the links of parity `0` and drop the others.  If the image of `P` has no `T`-torsion, a
multiplicative map that vanishes nowhere on a spanning set of links kills the `T`-torsion. -/
theorem map_eq_zero_of_even (hG : ∀ d : G, d + d = 0) (par : Link V → G)
    (hpar : ∀ α β, par (α.stack β) = par α + par β)
    (P : SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hP : ∀ L, P (SkeinModule.mk o R s u L) = if par L = 0 then SkeinModule.mk o R s u L else 0)
    {T : R} (htor : ∀ y, T • P y = 0 → P y = 0) {S : Set (Link V)}
    (hspan : Submodule.span R (SkeinModule.mk o R s u '' S) = ⊤)
    (mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hmul : ∀ α β : Link V, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β))
    (Φ : SkeinModule o R s u →+ X → ℂ) (hm : ∀ a b, Φ (mul a b) = Φ a * Φ b)
    (hne : ∀ L ∈ S, ∀ x, Φ (SkeinModule.mk o R s u L) x ≠ 0)
    {y : SkeinModule o R s u} (hy : T • y = 0) : Φ y = 0 := by
  obtain ⟨f, hf, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1
    (hspan ▸ Submodule.mem_top (x := y))
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hy ⊢
  rw [← Finset.sum_fiberwise_of_maps_to (g := par) (t := f.support.image par)
    fun L hL => Finset.mem_image_of_mem _ hL, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
  -- moved by `e`, the links of the parity of `e` are the even ones
  have hkey : P (mul (SkeinModule.mk o R s u e) (∑ L ∈ f.support, f L • SkeinModule.mk o R s u L)) =
      mul (SkeinModule.mk o R s u e)
        (∑ L ∈ f.support with par L = par e, f L • SkeinModule.mk o R s u L) := by
    simp only [map_sum, map_smul, hmul, hP, hpar, smul_ite, smul_zero]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact add_left_cancel (h.trans (hG (par e)).symm)
    · rw [h, hG]
  have hzero := htor (mul (SkeinModule.mk o R s u e)
    (∑ L ∈ f.support, f L • SkeinModule.mk o R s u L))
      (by rw [← map_smul, ← map_smul, hy, map_zero, map_zero])
  rw [hkey] at hzero
  funext x
  have h := congrArg (fun a => Φ a x) hzero
  simp only [hm, map_zero, Pi.mul_apply, Pi.zero_apply] at h
  exact (mul_eq_zero.1 h).resolve_left (hne e (hf he) x)

open scoped _root_.Classical in
/-- **The classical map kills torsion** once the projection to the even links has none. -/
theorem map_eq_zero_of_pow_smul_eq_zero {U : Type*} [TopologicalSpace U] {ι : U → Sbar}
    (hι : IsEmbedding ι) {s : Rˣ} {u : ↥(range ι)ᶜ → Rˣ} (hG : ∀ d : G, d + d = 0)
    (par : Link (range ι)ᶜ → G) (hpar : ∀ α β, par (α.stack β) = par α + par β)
    (P : SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hP : ∀ L, P (SkeinModule.mk o R s u L) = if par L = 0 then SkeinModule.mk o R s u L else 0)
    {T : R} (htor : ∀ y, T • P y = 0 → P y = 0)
    (hspan : Submodule.span R (SkeinModule.mk o R s u '' {L | ∃ (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤)
    (mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hmul : ∀ α β, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
      SkeinModule.mk o R s u (α.stack β))
    (Φ : SkeinModule o R s u →+ DecoratedSpace ι → ℂ) (hm : ∀ a b, Φ (mul a b) = Φ a * Φ b)
    (hval : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
        ∀ x, Φ (SkeinModule.mk o R s u L) x = classicalValue x c a)
    (m : ℕ) {y : SkeinModule o R s u} (hy : T ^ m • y = 0) : Φ y = 0 := by
  refine map_eq_zero_of_even hG par hpar P hP (T := T ^ m) (fun z => ?_) hspan mul hmul Φ hm
    (fun L ⟨p, q, c, a, h, he⟩ x => by
      rw [hval L p q c a h]; exact classicalValue_ne_zero hι h he x) hy
  clear hy
  induction m with
  | zero => simp
  | succ m ih =>
    intro hz
    rw [pow_succ', mul_smul, ← map_smul] at hz
    exact ih (by rw [← map_smul]; exact htor _ hz)

end Quantum

end Skein.RogerYang
