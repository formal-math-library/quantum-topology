/-
Linking numbers in the 3-sphere as degrees and as invariants of free homotopy.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.MilnorSublink
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeChange

/-!
# Linking numbers as degrees

The linking number of two components of a link of the 3-sphere is the degree, along the second
component, of a circle-valued function off the first component of degree one on a meridian of the
first.  It depends on the second component only through its free homotopy class in the complement
of the first.

## Main statements

* `SkeinStructure.NullType.sphereLinkingNumber_eq_degree`.
* `SkeinStructure.NullType.sphereLinkingNumber_eq_of_homotopy`,
  `SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction`.
-/

open Set Metric FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SkeinStructure.NullType

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The linking number as a degree.**  If a circle-valued function on the complement of a
component `i` has degree one on a meridian of an orientation-preserving tube of that component,
then its degree along another component is the linking number of the two. -/
theorem sphereLinkingNumber_eq_degree {i j : Fin n} (hij : i ≠ j)
    (T₀ : Knot.Tube (L.component i)) (hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3))
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle} (hΦ : ContinuousOn Φ (range (L i))ᶜ)
    (hmer : ∀ f : C(Circle, Circle), (∀ z : Circle, f z = Φ (T₀ 0 (0, z))) → Circle.degree f = 1)
    {a : ℤ} (hcur : ∀ g : C(Circle, Circle), (∀ z : Circle, g z = Φ (L j ((z : ℂ).arg))) →
      Circle.degree g = a) :
    L.sphereLinkingNumber i j = a := by
  obtain ⟨T, -, hT, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  have hT' : (T.componentTube i).PreservesOrientation (Manifold.sphereOrientation 3) :=
    fun _ p => hT i p
  let d : C(↥(range (L i))ᶜ, Circle) :=
    ⟨fun p => Φ p, hΦ.comp_continuous continuous_subtype_val fun p => p.2⟩
  let e' : (L.component i).complement ≃ₜ ↥(range (L i))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_knot (L.component i))
  let T' := T.componentTube i
  let m := (T₀.meridianLoop 0).map e'.symm.continuous
  let l := (T₀.parallelLoop 0).map e'.symm.continuous
  let m' := (T'.meridianLoop 0).map e'.symm.continuous
  let l' := (T'.parallelLoop 0).map e'.symm.continuous
  obtain ⟨k, γ, hγ, -⟩ := T₀.exists_path_meridian_parallel T' hT₀ hT' 0 m l m' l'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- the meridians of the two tubes
  let c₀ : C(Circle, (L.component i).complement) :=
    ⟨fun z => ⟨T₀ 0 (0, z), T₀.mem_complement 0 0 z.coe_ne_zero⟩,
      Continuous.subtype_mk ((T₀.continuous 0).comp (by fun_prop)) _⟩
  let c' : C(Circle, (L.component i).complement) :=
    ⟨fun z => ⟨T' 0 (0, z), T'.mem_complement 0 0 z.coe_ne_zero⟩,
      Continuous.subtype_mk ((T'.continuous 0).comp (by fun_prop)) _⟩
  have h₀ := representsLoop_fromPath m c₀ fun s => Subtype.ext (by
    show T₀ 0 (0, (Circle.exp (2 * Real.pi * s) : ℂ)) =
      T₀ 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))
    rw [Circle.coe_exp]; push_cast; rfl)
  have h' : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk m)) c' := by
    rw [← hγ, representsLoop_mulEquivOfPath_iff]
    refine representsLoop_fromPath m' c' fun s => Subtype.ext ?_
    show T' 0 (0, (Circle.exp (2 * Real.pi * s) : ℂ)) =
      T' 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))
    rw [Circle.coe_exp]; push_cast; rfl
  let d₀ : C((L.component i).complement, Circle) := d.comp (e' : C(_, _))
  have hdeg : Circle.degree (d₀.comp c') = 1 := by
    rw [← hmer (d₀.comp c₀) fun z => rfl]
    exact Multiplicative.ofAdd.injective (((Circle.representsLoop_iff _ _).1 (h'.map d₀)).symm.trans
      ((Circle.representsLoop_iff _ _).1 (h₀.map d₀)))
  -- the component `j`
  have : PathConnectedSpace ↥(range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  have hmemj : ∀ t, L j t ∈ (range (L i))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hij (L.injective hs).1
  let ℓ : C(Circle, ↥(range (L i))ᶜ) :=
    Knot.circleCurve (fun t => ⟨L j t, hmemj t⟩)
      (Continuous.subtype_mk (L.contMDiff j).continuous _)
      fun t => Subtype.ext (L.periodic j t)
  let x : ↥(range (L i))ᶜ := ⟨L j 0, hmemj 0⟩
  let lj : Path x x :=
    { toFun := fun s => ⟨L j (2 * Real.pi * s), hmemj _⟩
      continuous_toFun := Continuous.subtype_mk
        ((L.contMDiff j).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x]
      target' := by
        apply Subtype.ext
        have h := L.periodic j 0
        simpa [x] using h }
  have hlj : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk lj)) ℓ :=
    representsLoop_fromPath lj ℓ fun s => Subtype.ext (Knot.apply_arg_exp_eq (L.periodic j) _)
  let δ : Path x (T.framingBase i) := PathConnectedSpace.somePath _ _
  let φ : FundamentalGroup ↥(range (L i))ᶜ (T.framingBase i) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (d (T.framingBase i))).toMonoidHom.comp
      (FundamentalGroup.map d (T.framingBase i))
  have hval : ∀ (g : FundamentalGroup ↥(range (L i))ᶜ (T.framingBase i))
      (c : C(Circle, ↥(range (L i))ᶜ)), RepresentsLoop g c →
        φ g = Multiplicative.ofAdd (Circle.degree (d.comp c)) := fun g c hg =>
    (Circle.representsLoop_iff (d.comp c) _).1 (hg.map d)
  have hφ : φ (fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i))) =
      Multiplicative.ofAdd 1 := by
    rw [hval _ ((e' : C(_, _)).comp c') (representsLoop_fromPath _ _ fun s => Subtype.ext (by
      show T i (0, (Circle.exp (2 * Real.pi * s) : ℂ)) =
        T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
      rw [Circle.coe_exp]; push_cast; rfl))]
    exact congrArg Multiplicative.ofAdd hdeg
  have key := T.monoidHom_component_eq_sphereLinkingNumber hij
    ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)) lj (T.meridianLoop i) δ
    (fun _ => rfl) (fun _ => rfl) φ hφ
  rw [hval _ ℓ ((representsLoop_mulEquivOfPath_iff δ).2 hlj), hcur _ fun z => rfl] at key
  exact (Multiplicative.ofAdd.injective key).symm

/-- **Free homotopy.**  Two curves that are freely homotopic in the complement of a knot have the
same linking number with it. -/
theorem sphereLinkingNumber_eq_of_homotopy
    (L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = L' 0 t) {G : I × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : Continuous G) (hp : ∀ u, Function.Periodic (fun t => G (u, t)) (2 * Real.pi))
    (hoff : ∀ p, G p ∉ range (L 0)) (hG0 : ∀ t, G (0, t) = L 1 t)
    (hG1 : ∀ t, G (1, t) = L' 1 t) :
    L.sphereLinkingNumber 0 1 = L'.sphereLinkingNumber 0 1 := by
  obtain ⟨x, ψ, -, hψ⟩ := Knot.exists_monoidHom_eq_sphereLinkingNumber (L.component 0)
  have hmem : ∀ y ∉ range (L 0), y ∈ (L.component 0).complement := by
    intro y hy
    rw [Knot.Link.mem_complement]
    exact fun _ t ht => hy ⟨t, ht⟩
  have := (L.component 0).pathConnectedSpace_compl_range_sphere 0
  have : PathConnectedSpace (L.component 0).complement :=
    (Homeomorph.setCongr (Knot.Tube.coe_complement_knot (L.component 0))).symm.surjective
      |>.pathConnectedSpace (Homeomorph.continuous _)
  -- the value of `ψ` on the loop of the second component
  have hval : ∀ (M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      (∀ s, M 0 s = L 0 s) → ∀ ℓ : C(Circle, (L.component 0).complement),
        (∀ z : Circle, (ℓ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = M 1 ((z : ℂ).arg)) →
        ∃ g, RepresentsLoop g ℓ ∧ ψ g = Multiplicative.ofAdd (M.sphereLinkingNumber 0 1) := by
    intro M hM ℓ hℓ
    have h := hψ M hM (ℓ 1) (circleLoop ℓ) (PathConnectedSpace.somePath _ _) fun s => by
      show (ℓ (Circle.exp (2 * Real.pi * s)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [hℓ, Knot.apply_arg_exp_eq (M.periodic 1)]
    exact ⟨_, (representsLoop_mulEquivOfPath_iff _).2
      (representsLoop_fromPath _ _ fun s => rfl), h⟩
  let F : C(I × Circle, (L.component 0).complement) :=
    ⟨fun p => ⟨G (p.1, (p.2 : ℂ).arg), hmem _ (hoff _)⟩,
      Continuous.subtype_mk (Knot.continuous_apply_arg hG hp) _⟩
  let ℓ₀ : C(Circle, (L.component 0).complement) := F.comp ⟨fun z => ((0 : I), z), by fun_prop⟩
  let ℓ₁ : C(Circle, (L.component 0).complement) := F.comp ⟨fun z => ((1 : I), z), by fun_prop⟩
  have hhom : ℓ₀.Homotopic ℓ₁ :=
    ⟨{ toContinuousMap := F, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  obtain ⟨g, hg, hgL⟩ := hval L (fun _ => rfl) ℓ₀ fun _ => hG0 _
  obtain ⟨g', hg', hgL'⟩ := hval L' (fun s => (h0 s).symm) ℓ₁ fun _ => hG1 _
  have := RepresentsLoop.map_eq ψ (hg.of_homotopic hhom) hg'
  rw [hgL, hgL'] at this
  exact Multiplicative.ofAdd.injective this

/-- **Contractible curves.**  A curve that contracts in the complement of a knot does not link
it. -/
theorem sphereLinkingNumber_eq_zero_of_contraction
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    {G : I × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hG : Continuous G)
    (hp : ∀ u, Function.Periodic (fun t => G (u, t)) (2 * Real.pi))
    (hoff : ∀ p, G p ∉ range (L 0)) (hG0 : ∀ t, G (0, t) = L 1 t)
    (hG1 : ∀ t, G (1, t) = G (1, 0)) : L.sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨x, ψ, -, hψ⟩ := Knot.exists_monoidHom_eq_sphereLinkingNumber (L.component 0)
  have hmem : ∀ y ∉ range (L 0), y ∈ (L.component 0).complement := by
    intro y hy
    rw [Knot.Link.mem_complement]
    exact fun _ t ht => hy ⟨t, ht⟩
  have := (L.component 0).pathConnectedSpace_compl_range_sphere 0
  have : PathConnectedSpace (L.component 0).complement :=
    (Homeomorph.setCongr (Knot.Tube.coe_complement_knot (L.component 0))).symm.surjective
      |>.pathConnectedSpace (Homeomorph.continuous _)
  let F : C(I × Circle, (L.component 0).complement) :=
    ⟨fun p => ⟨G (p.1, (p.2 : ℂ).arg), hmem _ (hoff _)⟩,
      Continuous.subtype_mk (Knot.continuous_apply_arg hG hp) _⟩
  let ℓ : C(Circle, (L.component 0).complement) := F.comp ⟨fun z => ((0 : I), z), by fun_prop⟩
  have hnull : ℓ.Nullhomotopic := ⟨F (1, 1),
    ⟨{ toContinuousMap := F, map_zero_left := fun _ => rfl,
        map_one_left := fun z => Subtype.ext ((hG1 _).trans (hG1 _).symm) }⟩⟩
  have h := hψ L (fun _ => rfl) (ℓ 1) (circleLoop ℓ) (PathConnectedSpace.somePath _ _) fun s => by
    show G (0, (Circle.exp (2 * Real.pi * s) : ℂ).arg) = _
    rw [hG0, Knot.apply_arg_exp_eq (L.periodic 1)]
  rw [killsLoop_of_nullhomotopic ψ hnull _ ((representsLoop_mulEquivOfPath_iff _).2
    (representsLoop_fromPath _ _ fun s => rfl))] at h
  exact (Multiplicative.ofAdd.injective h.symm)

end SkeinStructure.NullType
