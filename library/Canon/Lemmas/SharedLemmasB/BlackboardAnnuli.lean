/-
The blackboard framing of a drawing without crossings, by annuli in the surface.
-/
import Canon.Diagram.Blackboard
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.FramedCurve
import Canon.Skein.Torus.Basic

/-!
# Annuli along a drawing without crossings

A family of disjoint closed curves on a surface `F` has a blackboard framing, given by thin annuli
around the curves in `F` (`IsBlackboardFraming`).  In the plane such a family is a diagram without
crossings, and the link over it has two further descriptions of this framing: by the field
perpendicular to the plane (`Knot.FramedLink.IsBlackboard`) and by the normals in the plane
(`Diagram.PlaneDiagram.IsBlackboardProjectionOf`).  All three give one framed link.

## Main results

* `SharedLemmasB.BlackboardAnnuli.exists_isBlackboardFraming`: the annuli of a plane diagram without
  crossings are the bands of a framed link of `ℝ³`, and every link over the diagram with one of the
  two fields is isotopic to it.
-/

open scoped Manifold ContDiff unitInterval
open Set Skein Diagram

namespace SharedLemmasB.BlackboardAnnuli

/-- A strip that closes up after the time `2π` is an annulus. -/
theorem exists_annulus {X : Type*} [TopologicalSpace X] {G : ℝ × ℝ → X} (hG : Continuous G)
    (hper : ∀ s, Function.Periodic (fun θ => G (θ, s)) (2 * Real.pi)) :
    ∃ N : C(Circle × I, X), ∀ θ (s : I), N (Circle.exp θ, s) = G (θ, s) := by
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  let f : C(ℝ × I, Circle × I) := ⟨Prod.map Circle.exp id, by fun_prop⟩
  have hf : Topology.IsQuotientMap f := (hexp.prodMap IsOpenQuotientMap.id).isQuotientMap
  let g : C(ℝ × I, X) := ⟨fun p => G (p.1, p.2), by fun_prop⟩
  have hg : Function.FactorsThrough g f := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    show G (a, s) = G (b, s)
    rw [hm]
    exact (hper s).int_mul m b
  exact ⟨hf.lift g hg, fun θ s => DFunLike.congr_fun (hf.lift_comp g hg) (θ, s)⟩

/-- **The three blackboard framings of a drawing without crossings agree.**  Around the curves of a
plane diagram `D` without crossings there are annuli `L` in the plane which are the bands of a
framed link `K₀` of `ℝ³` at height zero.  A link over `D` whose field is perpendicular to the plane
of `D`, or lies in it and is perpendicular to the link, is isotopic to `K₀`. -/
theorem exists_isBlackboardFraming {n : ℕ} {D : PlaneDiagram n} (hD : D.crossings = ∅) :
    ∃ (K₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (w : ℝ)
      (L : _root_.FramedLink (EuclideanSpace ℝ (Fin 2) × Ioo (-1 : ℝ) 1)), 0 < w ∧
      IsBandFamily (𝓡 3) (K₀.bandOfWidth w) ∧ IsBlackboardFraming (⋃ i, range (D i)) L ∧
      (fun p => joinEuclidean (p.1, p.2)) '' L.ribbon = bandSet (K₀.bandOfWidth w) ∧
      ∀ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, D.IsBlackboardProjectionOf K ∨
        K.IsBlackboard ∧ D.IsProjectionOf K.toLink → K.IsotopicB K₀ := by
  have hno : ∀ i j s t, D i s = D j t → SameParam i j s t := fun i j s t h => by
    by_contra hne
    exact (hD ▸ (⟨i, j, s, t, rfl, h.symm, hne⟩ : D i s ∈ D.crossings) : D i s ∈ (∅ : Set _))
  have hv : ∀ x : EuclideanSpace ℝ (Fin 2), vertProj (joinEuclidean (x, 0)) = x := fun x =>
    congrArg Prod.fst (split_joinEuclidean (x, 0))
  have hc : ∀ i, ContDiff ℝ ∞ fun t => joinEuclidean (D i t, 0) := fun i =>
    contDiff_joinEuclidean.comp ((D.contDiff i).prodMk contDiff_const)
  let L₀ := Knot.Link.ofContDiff (fun i t => joinEuclidean (D i t, 0)) hc
    (fun i t => congrArg (fun x => joinEuclidean (x, 0)) (D.periodic i t))
    (fun i t h => D.deriv_ne_zero i t (by
      have h1 := planeCoordinates.hasFDerivAt.comp_hasDerivAt t
        ((hc i).differentiable (by simp) t).hasDerivAt
      rw [h, map_zero] at h1
      exact (h1.congr_of_eventuallyEq (.of_forall fun s => (hv (D i s)).symm)).deriv))
    fun i j s t h => hno i j s t (congrArg Prod.fst (injective_joinEuclidean h))
  have hproj : D.IsProjectionOf L₀ :=
    ⟨fun i t => (hv _).symm, fun i j s t h hne => absurd (hno i j s t h) hne⟩
  let K₀ := horizontalFramed L₀ hproj.deriv_horizontal
  obtain ⟨ε, hε, hinj, hind⟩ := K₀.exists_pos_band
  let G : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    K₀.toFun i p.1 + (ε * (2 * p.2 - 1)) • K₀.framing i p.1
  have hG : ∀ i p, joinEuclidean (vertProj (G i p), 0) = G i p := fun i p => by
    have h2 : G i p 2 = 0 := by
      simp [G, K₀, L₀, joinEuclidean, Knot.Link.ofContDiff]
    exact (congrArg (fun z => joinEuclidean (vertProj (G i p), z)) h2.symm).trans
      (joinEuclidean_split _)
  have hGc : ∀ i, Continuous fun p => vertProj (G i p) := fun i =>
    planeCoordinates.continuous.comp (((K₀.toLink.contDiff i).continuous.comp continuous_fst).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ => ε * (2 * p.2 - 1)).smul
        ((K₀.contDiff_framing i).continuous.comp continuous_fst)))
  choose N hN using fun i => exists_annulus (hGc i) fun s θ => by
    show vertProj (K₀.toFun i (θ + 2 * Real.pi) + _ • K₀.framing i (θ + 2 * Real.pi)) = _
    rw [K₀.toLink.periodic i θ, K₀.periodic_framing i θ]
  let A : AnnulusSystem (EuclideanSpace ℝ (Fin 2)) :=
    { ι := Fin n
      toFun := N
      injective := by
        rintro ⟨i, z, s⟩ ⟨j, z', s'⟩ h
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        obtain ⟨θ', rfl⟩ := Circle.exp_surjective z'
        have h1 : vertProj (G i (θ, s)) = vertProj (G j (θ', s')) :=
          (hN i θ s).symm.trans (h.trans (hN j θ' s'))
        have h2 : G i (θ, s) = G j (θ', s') := by rw [← hG, h1, hG]
        have hb : ∀ s : I, |ε * (2 * (s : ℝ) - 1)| ≤ ε := fun s => by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_of_le_one_right hε.le
            (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
        obtain ⟨rfl, hs, k, hk⟩ := hinj i j θ θ' _ _ (hb s) (hb s') h2
        have hs' : s = s' := Subtype.ext (by linarith [mul_left_cancel₀ hε.ne' hs])
        have hz : Circle.exp θ = Circle.exp θ' := Circle.exp_eq_exp.2 ⟨k, by linarith⟩
        rw [hs', hz] }
  refine ⟨K₀, ε / 2, A.blackboard, half_pos hε,
    K₀.isBandFamily_bandOfWidth (half_pos hε) (half_le_self hε.le) hinj hind, ⟨A, ?_, rfl⟩, ?_, ?_⟩
  · refine iUnion_congr fun i => ?_
    ext x
    have hD' : ∀ θ, N i (Circle.exp θ, ⟨1 / 2, by norm_num, by norm_num⟩) = D i θ := fun θ => by
      rw [hN]
      simp only [G]
      norm_num
      exact hv _
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, (hD' θ).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨Circle.exp θ, hD' θ⟩
  · have hpt : ∀ i θ (s : I), joinEuclidean (N i (Circle.exp θ, FramedLink.band s), 1 / 2 - 1 / 2) =
        K₀.toFun i θ + (ε / 2 * (2 * s - 1)) • K₀.framing i θ := fun i θ s => by
      rw [sub_self, hN, hG]
      show _ + (ε * (2 * ((1 + 2 * (s : ℝ)) / 4) - 1)) • _ = _
      congr 2
      ring
    ext x
    constructor
    · rintro ⟨_, ⟨i, z, s, rfl⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨i, θ / (2 * Real.pi), 2 * s - 1,
        abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ?_⟩
      refine Eq.trans ?_ (hpt i θ s).symm
      show K₀.toFun i (2 * Real.pi * (θ / (2 * Real.pi))) +
        _ • K₀.framing i (2 * Real.pi * (θ / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ θ Real.two_pi_pos.ne']
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨_, ⟨i, Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, by linarith, by linarith⟩, rfl⟩,
        (hpt i _ _).trans ?_⟩
      show _ + (ε / 2 * (2 * ((t + 1) / 2) - 1)) • _ = _ + (ε / 2 * t) • _
      congr 3
      ring
  · rintro K (hK | ⟨hK, hp⟩)
    · exact (hK.1.isotopic_horizontalFramed hK.2).trans (hK.1.horizontalFramed_isotopic hproj)
    · have e : K = Knot.FramedLink.blackboard K.toLink vertical hp.vertical_ne_smul_deriv :=
        Knot.FramedLink.ext' (fun _ _ => rfl) fun i t => hK i t
      rw [e]
      exact hp.blackboard_isotopic_horizontalFramed.trans (hp.horizontalFramed_isotopic hproj)

end SharedLemmasB.BlackboardAnnuli
