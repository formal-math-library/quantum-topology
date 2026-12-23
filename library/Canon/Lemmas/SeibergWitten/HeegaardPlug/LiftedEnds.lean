/-
The lifts of the ends of a disc to the coordinates of the collars.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassExistence
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField

/-!
# Lifted ends of discs

The boundary of a disc in the symmetric product lies on the curves of a Heegaard diagram, and it has
lifts to the coordinates of their collars. A map of the surface to the circle gives one on the disc.
So from the beginning to the end of the disc it turns equally along both families of curves.

## Main definition

* `SeibergWitten.HeegaardPlug.AreLiftedEnds P x' y'`

## Main result

* `SeibergWitten.HeegaardPlug.areLiftedEnds_of_isWhitneyDisk`
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- From the coordinates `x'` in the collars `P` of the curves to the coordinates `y'` each map of
the surface to the circle turns equally along the two families of curves. -/
def AreLiftedEnds (P : Fin g ⊕ Fin g → ℂ → S) (x' y' : Fin g ⊕ Fin g → ℝ) : Prop :=
  ∀ (u : C(S, Circle)) (U : Fin g ⊕ Fin g → ℝ → ℝ), (∀ j, Continuous (U j)) →
    (∀ j t, Circle.exp (U j t) = u (P j t)) → ∑ j, zeroSign j * (U j (y' j) - U j (x' j)) = 0

/-- **The boundary of a disc** runs from the lift of one end to that of the other. -/
theorem areLiftedEnds_of_isWhitneyDisk [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u) {w δ : ℝ} (hδ : 0 < δ)
    {P : Fin g ⊕ Fin g → ℂ → S} (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
    {f : Fin g ⊕ Fin g → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) {x' y' : Fin g ⊕ Fin g → ℝ}
    (hx : ∀ j, Tendsto (f j) atBot (𝓝 (x' j))) (hy : ∀ j, Tendsto (f j) atTop (𝓝 (y' j)))
    (hfu : ∀ j s, P j (f j s) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2), s))) :
    AreLiftedEnds P x' y' := by
  intro φ U hU hφ
  have h0 : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨t, ht⟩ := Circle.exp_surjective ((ClassExistence.productMap φ).comp u ⟨I, h1⟩)
  obtain ⟨Θ, -, hΘ⟩ := TorusDisk.exists_lift_circle ((ClassExistence.productMap φ).comp u) _ t ht
  have hW : IsWhitneyDisk univ univ (Θ ⟨-I, h0⟩) (Θ ⟨I, h1⟩) Θ :=
    ⟨fun z hz => congrArg Θ (Subtype.ext hz), fun z hz => congrArg Θ (Subtype.ext hz),
      fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  -- the turns along one family
  have key {i : Fin g → Fin g ⊕ Fin g} {c : Fin g → Circle → S} (hc : IsCurveFamily c) {r : ℝ}
      (hr : r ∈ Icc (0 : ℝ) 1) (hi : ∀ k, r = 1 / 2 + zeroSign (i k) * (1 / 2))
      (hic : ∀ k, Sum.elim a b (i k) = c k) (hT : ∀ s, stripForm u (r, s) ∈ torus (range ∘ c)) :
      ∑ k, (U (i k) (y' (i k)) - U (i k) (x' (i k))) = Θ ⟨I, h1⟩ - Θ ⟨-I, h0⟩ := by
    have h2 (s : ℝ) : Circle.exp (∑ k, U (i k) (f (i k) s)) = Circle.exp (stripForm Θ (r, s)) := by
      have h3 : stripForm u (r, s) = SymmetricProductSpace.mk fun k => P (i k) (f (i k) s) := by
        obtain ⟨p, hp, h⟩ := hT s
        rw [← h]
        congr 1
        ext1 k
        have h4 := hi k ▸ hfu (i k) s
        rw [← h, mem_points_mk] at h4
        obtain ⟨l, hl⟩ := h4
        have h5 : P (i k) (f (i k) s) ∈ range (c k) :=
          hic k ▸ ((hP (i k)).mem_iff _ (by simpa using hδ)).2 (ofReal_im _)
        have h6 : l = k := by
          by_contra hne
          exact disjoint_left.1 (hc.disjoint hne) (hp l) (hl ▸ h5)
        rw [← hl, h6]
      have h4 : stripMap (Complex.equivRealProdCLM.symm (r, s)) ∈ closedBall (0 : ℂ) 1 :=
        StripDisc.stripMap_mem_closedBall (by rwa [StripDisc.re_equivRealProdCLM_symm])
      rw [StripDisc.stripForm_eq, StripDisc.diskExtension_apply h4, hΘ, ContinuousMap.comp_apply,
        ← StripDisc.diskExtension_apply h4, ← StripDisc.stripForm_eq, h3,
        ClassExistence.productMap_mk]
      simp only [← hφ]
      exact map_sum Circle.expHom (fun k => U (i k) (f (i k) s)) Finset.univ
    have h3 : Tendsto (fun s => stripForm Θ (r, s)) atTop (𝓝 (Θ ⟨I, h1⟩)) := fun W hW' => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hW hW'
      rw [mem_map]
      filter_upwards [eventually_ge_atTop R] with s hs using hR ⟨hr, hs⟩
    have h4 : Tendsto (fun s => stripForm Θ (r, s)) atBot (𝓝 (Θ ⟨-I, h0⟩)) := fun W hW' => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hW hW'
      rw [mem_map]
      filter_upwards [eventually_le_atBot (-R)] with s hs
      simpa using hR (x := (r, -s)) ⟨hr, le_neg.1 hs⟩
    have h5 {l : Filter ℝ} {z : Fin g ⊕ Fin g → ℝ} (hz : ∀ j, Tendsto (f j) l (𝓝 (z j))) :
        Tendsto (fun s => ∑ k, U (i k) (f (i k) s)) l (𝓝 (∑ k, U (i k) (z (i k)))) :=
      tendsto_finsetSum _ fun k _ => ((hU _).tendsto _).comp (hz _)
    have h6 (s : ℝ) : ∑ k, U (i k) (f (i k) 0) - stripForm Θ (r, 0) =
        ∑ k, U (i k) (f (i k) s) - stripForm Θ (r, s) :=
      Surgery.sub_eq_sub_of_exp_eq (P := fun s => ∑ k, U (i k) (f (i k) s))
        (Q := fun s => stripForm Θ (r, s)) isPreconnected_univ (by fun_prop)
        ((StripDisc.continuousOn_stripForm Θ).comp (by fun_prop) fun s _ => ⟨hr, mem_univ s⟩)
        (fun s _ => h2 s) (mem_univ s) (mem_univ 0)
    have h7 := tendsto_nhds_unique ((h5 hy).sub h3) (tendsto_const_nhds.congr h6)
    have h8 := tendsto_nhds_unique ((h5 hx).sub h4) (tendsto_const_nhds.congr h6)
    rw [Finset.sum_sub_distrib]
    linarith
  have h2 := key ha (i := Sum.inl) (right_mem_Icc.2 zero_le_one) (fun _ => by norm_num [zeroSign])
    (fun _ => rfl) (StripDisc.stripForm_mem_of_one hu)
  have h3 := key hb (i := Sum.inr) (left_mem_Icc.2 zero_le_one) (fun _ => by norm_num [zeroSign])
    (fun _ => rfl) (StripDisc.stripForm_mem_of_zero hu)
  simp only [Fintype.sum_sum_type, zeroSign, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
    Finset.sum_neg_distrib]
  linarith

end SeibergWitten.HeegaardPlug
