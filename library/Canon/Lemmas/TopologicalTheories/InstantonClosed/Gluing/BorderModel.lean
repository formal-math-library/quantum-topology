/-
Framings read in a Banach space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Framings read in a Banach space

Let the admitted unknowns of a map map injectively to a normed space.  If a linear operator there
finds the images of the solutions of a bordered equation, and each of its values on admitted data
is such an image, the border is a framing.  Where the borders of a family move, the relative sign
against a fixed framing is locally constant, if the solutions of that framing for the moving
vectors are continuous under the moving functions.

## Main definitions

* `FarTopology.InstantonClosed.IsBorderModel`: a bordered equation read in a normed space.

## Main results

* `FarTopology.InstantonClosed.IsBorderModel.isFraming`: the framing.
* `FarTopology.InstantonClosed.isContinuousFraming_of_model`: continuous framings.
* `FarTopology.InstantonClosed.eventually_relSign_eq`: the locally constant relative sign.
-/

open Set Filter Topology
open SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Submodule ℝ V}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The equation of `D` bordered by `b` on `E` is the operator `R` in the space `Z`: the solutions
in `E` are those whose image is the value of `R`, and every value on data from `E` is an image. -/
structure IsBorderModel (D : V → V) (b : Border V V) (Φ : E →ₗ[ℝ] Z)
    (R : Z × (Fin b.n → ℝ) →L[ℝ] Z × (Fin b.m → ℝ)) : Prop where
  /-- The reading is injective. -/
  injective : Function.Injective Φ
  /-- The solutions. -/
  iff : ∀ (f u : E) (y : Fin b.n → ℝ) (p : Fin b.m → ℝ),
    Border.extend D b.ψ b.Q b.M ((u : V), p) = ((f : V), y) ↔ R (Φ f, y) = (Φ u, p)
  /-- Values on admitted data are images. -/
  exists_eq : ∀ (f : E) (y : Fin b.n → ℝ), ∃ u : E, (R (Φ f, y)).1 = Φ u

namespace IsBorderModel

variable {D : V → V} {b : Border V V} {Φ : E →ₗ[ℝ] Z}
  {R : Z × (Fin b.n → ℝ) →L[ℝ] Z × (Fin b.m → ℝ)} {Q0 : Set (V → ℝ)}

/-- **The framing.** -/
theorem isFraming (h : IsBorderModel D b Φ R) (hψ : ∀ j, b.ψ j ∈ E)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (hQlin : ∀ q ∈ Q0, IsLinearMap ℝ fun u : E => q u) : b.IsFraming D E E Q0 := by
  refine ⟨hψ, hQ, fun u hu v hv => funext fun i => ?_, fun c u hu => funext fun i => ?_,
    fun f hf y => ?_⟩
  · exact (hQlin _ (hQ i)).map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact (hQlin _ (hQ i)).map_smul c ⟨u, hu⟩
  · obtain ⟨u, hu⟩ := h.exists_eq ⟨f, hf⟩ y
    refine ⟨((u : V), (R (Φ ⟨f, hf⟩, y)).2),
      ⟨u.2, (h.iff ⟨f, hf⟩ u y _).2 (Prod.ext hu rfl)⟩, ?_⟩
    rintro ⟨u', p'⟩ ⟨hu', hx⟩
    have h' := (h.iff ⟨f, hf⟩ ⟨u', hu'⟩ y p').1 hx
    rw [h'] at hu ⊢
    rw [← h.injective hu]

/-- The solution is the one of the operator. -/
theorem solve_eq (h : IsBorderModel D b Φ R) (hf : b.IsFraming D E E Q0) (f : E)
    (y : Fin b.n → ℝ) :
    ∃ u : E, Border.solve D (E : Set V) b.ψ b.Q b.M ((f : V), y) =
        ((u : V), (R (Φ f, y)).2) ∧ Φ u = (R (Φ f, y)).1 := by
  obtain ⟨u, hu⟩ := h.exists_eq f y
  exact ⟨u, Border.solve_eq (hf.2.2.2.2 _ f.2 y)
    ⟨u.2, (h.iff f u y _).2 (Prod.ext hu rfl)⟩, hu.symm⟩

end IsBorderModel

variable {X : Type*} [TopologicalSpace X] {Q0 : Set (V → ℝ)}

/-- **Continuous framings.**  A border read by operators which depend continuously on the
parameter is a continuous framing, if the admitted forms are continuous on the space. -/
theorem isContinuousFraming_of_model {D : X → V → V} {S : Set X} {g : Border V V}
    {Φ : E →ₗ[ℝ] Z} {R : X → Z × (Fin g.n → ℝ) →L[ℝ] Z × (Fin g.m → ℝ)}
    (hR : ContinuousOn R S) (h : ∀ x ∈ S, IsBorderModel (D x) g Φ (R x))
    (hψ : ∀ j, g.ψ j ∈ E) (hQ : ∀ i, (fun u => g.Q u i) ∈ Q0)
    (hQlin : ∀ q ∈ Q0, IsLinearMap ℝ fun u : E => q u)
    (hL : ∀ q ∈ Q0, ∃ L : Z →L[ℝ] ℝ, ∀ u : E, q u = L (Φ u)) :
    IsContinuousFraming D (E : Set V) E Q0 S g := by
  have hfr : ∀ x ∈ S, g.IsFraming (D x) E E Q0 := fun x hx => (h x hx).isFraming hψ hQ hQlin
  refine ⟨hfr, fun f hf y => ?_⟩
  have hv : ContinuousOn (fun x => R x (Φ ⟨f, hf⟩, y)) S :=
    (ContinuousLinearMap.apply ℝ (Z × (Fin g.m → ℝ)) (Φ ⟨f, hf⟩, y)).continuous.comp_continuousOn
      hR
  refine ⟨hv.snd.congr fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨u, hu, -⟩ := (h x hx).solve_eq (hfr x hx) ⟨f, hf⟩ y
    exact congrArg Prod.snd hu
  · obtain ⟨L, hL⟩ := hL q hq
    refine (L.continuous.comp_continuousOn hv.fst).congr fun x hx => ?_
    obtain ⟨u, hu, hΦ⟩ := (h x hx).solve_eq (hfr x hx) ⟨f, hf⟩ y
    show q _ = L (R x (Φ ⟨f, hf⟩, y)).1
    rw [← hΦ, ← hL u]
    exact congrArg q (congrArg Prod.fst hu)

/-- **Locally constant relative signs.**  A family of framings of one level keeps its relative
sign against a fixed framing near a point, if the solutions of the fixed framing for combinations
of the moving vectors and a fixed one are continuous there, as tested by the moving functions and
by the admitted forms. -/
theorem eventually_relSign_eq {D : X → V → V} {m n : ℕ} {ψ : X → Fin m → V}
    {Q : X → V → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {g : Border V V} {S : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ S) (hD : ∀ x ∈ S, IsLinearMap ℝ fun u : E => D x u)
    (hf : ∀ x ∈ S, Border.IsFraming (⟨m, n, ψ x, Q x, M⟩ : Border V V) (D x) E E Q0)
    (hg : ∀ x ∈ S, g.IsFraming (D x) E E Q0)
    (hc : ∀ (a : Fin m → ℝ), ∀ w ∈ E, ∀ y : Fin g.n → ℝ,
      let s := fun x => Border.solve (D x) (E : Set V) g.ψ g.Q g.M (∑ j, a j • ψ x j + w, y)
      ContinuousWithinAt (fun x => (s x).2) S x₀ ∧
        (∀ i, ContinuousWithinAt (fun x => Q x (s x).1 i) S x₀) ∧
        ∀ q ∈ Q0, ContinuousWithinAt (fun x => q (s x).1) S x₀) :
    ∀ᶠ x in 𝓝[S] x₀,
      relSign (D x) (E : Set V) E Q0 (⟨m, n, ψ x, Q x, M⟩ : Border V V) g =
        relSign (D x₀) (E : Set V) E Q0 (⟨m, n, ψ x₀, Q x₀, M⟩ : Border V V) g := by
  set f : X → Border V V := fun x => ⟨m, n, ψ x, Q x, M⟩ with hfdef
  have hidx : n + g.m = g.n + m :=
    (hf x₀ hx₀).index_eq (hD x₀ hx₀) (hg x₀ hx₀)
  set μ := g.m + m with hμ
  set ν := g.n + m with hν
  set F : X → Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ := fun x =>
    Border.compMatrix (D x) (E : Set V) ((f x).padψ μ) (g.padψ μ) ((f x).padQ ν) (g.padQ ν)
      ((f x).padM μ ν) (g.padM μ ν)
  have key : ContinuousWithinAt F S x₀ := by
    refine continuousWithinAt_pi.2 fun l => continuousWithinAt_pi.2 fun k => ?_
    set a : Fin m → ℝ :=
      Sum.elim (fun j : Fin μ => fun i : Fin m => if (j : ℕ) = i then (1 : ℝ) else 0)
        (fun _ => 0) k
    set w : V := Sum.elim (fun j => -g.padψ μ j) (fun _ : Fin ν => 0) k
    set y : Fin ν → ℝ := Sum.elim (fun _ : Fin μ => 0) (fun i => Pi.single i 1) k
    have hw : w ∈ E := by
      rcases k with j | i
      · exact E.neg_mem ((hg x₀ hx₀).padψ_mem E.zero_mem _ j)
      · exact E.zero_mem
    have hk : ∀ x, Sum.elim (fun j => ((f x).padψ μ j - g.padψ μ j, (0 : Fin ν → ℝ)))
        (fun i => ((0 : V), Pi.single i (1 : ℝ))) k = (∑ j, a j • ψ x j + w, y) := fun x => by
      rcases k with j | i
      · refine Prod.ext ?_ rfl
        simp only [a, w, Sum.elim_inl, ite_smul, one_smul, zero_smul, ← sub_eq_add_neg]
        congr 1
        by_cases h : (j : ℕ) < m
        · rw [show (f x).padψ μ j = ψ x ⟨j, h⟩ from dif_pos h]
          rw [Finset.sum_eq_single ⟨(j : ℕ), h⟩ (fun i _ hi => if_neg fun e => hi (Fin.ext e.symm))
            (fun hi => absurd (Finset.mem_univ _) hi), if_pos rfl]
        · rw [show (f x).padψ μ j = 0 from dif_neg h]
          exact (Finset.sum_eq_zero fun (i : Fin m) _ => if_neg fun (e : (j : ℕ) = (i : ℕ)) =>
            h (by rw [e]; exact i.2)).symm
      · simp [a, w, y]
    obtain ⟨hp, hQc, hq⟩ := hc a w hw fun i => y (Fin.castAdd m i)
    set s := fun x => Border.solve (D x) (E : Set V) g.ψ g.Q g.M
      (∑ j, a j • ψ x j + w, fun i => y (Fin.castAdd m i))
    have hsolve : ∀ x ∈ S, Border.solve (D x) (E : Set V) (g.padψ μ) (g.padQ ν) (g.padM μ ν)
        (∑ j, a j • ψ x j + w, y) =
          ((s x).1, Fin.append (s x).2 fun i => y (Fin.natAdd g.n i)) := fun x hx => by
      have hmem : ∑ j, a j • ψ x j + w ∈ E :=
        E.add_mem (E.sum_mem fun j _ => E.smul_mem _ ((hf x hx).1 j)) hw
      obtain ⟨hu, hs⟩ := Border.solve_spec
        ((hg x hx).2.2.2.2 _ hmem fun i => y (Fin.castAdd m i)).exists
      refine Border.solve_eq ((hg x hx).existsUnique_pad m hmem y) ⟨hu, ?_⟩
      rw [Border.extend_pad]
      refine Prod.ext ?_ ?_
      · simpa [Border.extend] using congrArg Prod.fst hs
      · simp only [Fin.append_left, Fin.append_right]
        rw [show (g.Q _ + g.M.mulVec _) = fun i => y (Fin.castAdd m i) from congrArg Prod.snd hs]
        exact Fin.append_castAdd_natAdd (f := y)
    have hp' : ContinuousWithinAt (fun x => Fin.append (s x).2 fun i => y (Fin.natAdd g.n i)) S x₀ :=
      continuousWithinAt_pi.2 fun j => Fin.addCases
        (fun j => by simpa [s] using continuousWithinAt_pi.1 hp j)
        (fun j => by simpa using continuousWithinAt_const) j
    refine ContinuousWithinAt.congr (f := fun x =>
      (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k +
        Sum.elim (Fin.append (s x).2 fun i => y (Fin.natAdd g.n i))
          ((f x).padQ ν (s x).1 - g.padQ ν (s x).1 +
            ((f x₀).padM μ ν - g.padM μ ν).mulVec
              (Fin.append (s x).2 fun i => y (Fin.natAdd g.n i))) l) ?_
      (fun x hx => ?_) ?_
    · refine continuousWithinAt_const.add ?_
      rcases l with j | i
      · exact continuousWithinAt_pi.1 hp' j
      · refine (ContinuousWithinAt.sub ?_ ?_).add ?_
        · by_cases h : (i : ℕ) < n
          · exact ((hQc ⟨i, h⟩).congr (fun x _ => dif_pos h) (dif_pos h))
          · exact (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x _ => dif_neg h) (dif_neg h)
        · by_cases h : (i : ℕ) < g.n
          · exact ((hq _ ((hg x₀ hx₀).2.1 ⟨i, h⟩)).congr (fun x _ => dif_pos h) (dif_pos h))
          · exact (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x _ => dif_neg h) (dif_neg h)
        · simp only [Matrix.mulVec, dotProduct]
          exact tendsto_finsetSum _ fun j _ =>
            continuousWithinAt_const.mul (continuousWithinAt_pi.1 hp' j)
    · simp only [F, Border.compMatrix, Matrix.of_apply, hk, hsolve x hx]
      rfl
    · simp only [F, Border.compMatrix, Matrix.of_apply, hk, hsolve x₀ hx₀]
  have hdet : ContinuousWithinAt (fun x => (F x).det) S x₀ :=
    (continuous_id.matrix_det.continuousAt).comp_continuousWithinAt key
  have hne : ∀ x ∈ S, (F x).det ≠ 0 := fun x hx =>
    Border.IsUniquelySolvable.det_compMatrix_ne_zero (hD x hx)
      ((hf x hx).isUniquelySolvable_pad g.m (by show μ = m + g.m; omega)
        (by show ν = n + g.m; omega))
      ((hg x hx).isUniquelySolvable_pad m rfl rfl)
  have hsign : ∀ᶠ r in 𝓝 (F x₀).det, SignType.sign r = SignType.sign (F x₀).det := by
    rcases lt_or_gt_of_ne (hne x₀ hx₀) with h | h
    · filter_upwards [eventually_lt_nhds h] with r hr
      rw [sign_neg hr, sign_neg h]
    · filter_upwards [eventually_gt_nhds h] with r hr
      rw [sign_pos hr, sign_pos h]
  filter_upwards [hdet.eventually hsign, self_mem_nhdsWithin] with x hx hxS
  have e : ∀ z ∈ S, relSign (D z) (E : Set V) E Q0 (f z) g =
      (SignType.sign (F z).det : ℤ) := fun z hz =>
    relSign_eq (hD z hz) (hf z hz) (hg z hz) (a := g.m) (b := m)
      (by show μ = m + g.m; omega) (by show ν = n + g.m; omega) rfl rfl
  rw [show (⟨m, n, ψ x, Q x, M⟩ : Border V V) = f x from rfl,
    show (⟨m, n, ψ x₀, Q x₀, M⟩ : Border V V) = f x₀ from rfl, e x hxS, e x₀ hx₀, hx]

end FarTopology.InstantonClosed

end
