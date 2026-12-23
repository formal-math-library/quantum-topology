/-
Links given by periodic curves and by maps of circles.
-/
import Canon.Lemmas.Knot.CircleMap
import Canon.Topology.Knot.Isotopy.LinkClass

/-!
# The two models of links in Euclidean three-space

A link in `ℝ³` with numbered components is given in this library by periodic curves (`Knot.Link`)
and by maps of the unit circle (`ParametrizedLink`).  The two are the same data, with the same
isotopies and the same isotopies of links with unnumbered components.

## Main definitions

* `SharedLemmasB.ParametrizedLinks.linkEquiv n`: the links of the two models correspond.

## Main results

* `SharedLemmasB.ParametrizedLinks.isotopicB_linkEquiv_iff`: isotopy.
* `SharedLemmasB.ParametrizedLinks.equivalent_linkEquiv_iff`: isotopy after a renumbering.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.ParametrizedLinks

variable {n : ℕ}

/-- The links given by maps of the circle are the links given by periodic curves: the parameter `t`
of a curve is the point `e^{it}` of the circle. -/
noncomputable def linkEquiv (n : ℕ) :
    ParametrizedLink n ≃
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n where
  toFun L := Knot.Link.ofContDiff (fun i t => L.toFun (i, Circle.exp t)) L.contDiff'
    (fun i t => congrArg (fun z => L.toFun (i, z)) (Circle.periodic_exp t)) L.deriv_ne_zero'
    fun i j s t h => by
      obtain ⟨hij, hst⟩ := Prod.mk.inj (L.injective' h)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
      exact ⟨hij, m, by linarith⟩
  invFun K :=
    { toFun := fun p => K p.1 (Complex.arg p.2)
      injective' := fun p q h => by
        obtain ⟨hij, k, hk⟩ := K.injective h
        refine Prod.ext hij ?_
        rw [← Circle.exp_arg p.2, ← Circle.exp_arg q.2]
        exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      contDiff' := fun i => by
        simpa only [Knot.apply_arg_exp (K.periodic i)] using K.contDiff i
      deriv_ne_zero' := fun i t => by
        simpa only [Knot.apply_arg_exp (K.periodic i)] using K.deriv_ne_zero i t }
  left_inv L := by
    have ext : ∀ {L L' : ParametrizedLink n}, L.toFun = L'.toFun → L = L' := by
      rintro ⟨⟩ ⟨⟩ rfl
      rfl
    exact ext (funext fun p => congrArg (fun z => L.toFun (p.1, z)) (Circle.exp_arg p.2))
  right_inv K := Knot.Link.ext fun i t => Knot.apply_arg_exp (K.periodic i) t

/-- The curve of a component at a parameter. -/
@[simp] theorem linkEquiv_apply (L : ParametrizedLink n) (i : Fin n) (t : ℝ) :
    linkEquiv n L i t = L.toFun (i, Circle.exp t) := rfl

/-- **Isotopy in the two models.**  Two links are isotopic as periodic curves exactly when they are
isotopic as maps of the circle. -/
theorem isotopicB_linkEquiv_iff {L L' : ParametrizedLink n} :
    (linkEquiv n L).IsotopicB (linkEquiv n L') ↔ L.Isotopic L' := by
  constructor
  · rintro ⟨F, hF, h0, h1⟩
    refine ⟨Set.univ, fun u => (linkEquiv n).symm (F u), fun i => ⟨Set.ordConnected_univ, ?_⟩,
      0, Set.mem_univ _, 1, Set.mem_univ _, (Equiv.symm_apply_eq _).2 h0,
      (Equiv.symm_apply_eq _).2 h1⟩
    refine ContDiff.contDiffOn ?_
    convert Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i) using 2 with p
    exact Knot.apply_arg_exp ((F p.1).periodic i) p.2
  · rintro ⟨I, F, hF, a, ha, b, hb, rfl, rfl⟩
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · rw [show linkEquiv n (F a) = linkEquiv n (F b) from Knot.Link.ext fun i => hn.elim i]
      exact .refl _
    · exact Knot.Link.isotopic_of_contMDiffOn_family (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F := fun u => linkEquiv n (F u)) (hF i₀).1 (fun i => by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact contMDiffOn_iff_contDiffOn.2 (hF i).2) ha hb

/-- Renumbering the components in the two models. -/
theorem linkEquiv_permute (L : ParametrizedLink n) (σ : Equiv.Perm (Fin n)) :
    linkEquiv n (L.permute σ) = (linkEquiv n L).reindex σ := rfl

/-- **Isotopy of links with unnumbered components in the two models.** -/
theorem equivalent_linkEquiv_iff {L L' : ParametrizedLink n} :
    (linkEquiv n L).Equivalent (linkEquiv n L') ↔ L.IsotopicUnnumbered L' := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := h.symm
    exact ⟨σ, isotopicB_linkEquiv_iff.1 hσ.symm⟩
  · rintro ⟨σ, hσ⟩
    exact Knot.Link.Equivalent.symm ⟨σ, (isotopicB_linkEquiv_iff.2 hσ).symm⟩

end SharedLemmasB.ParametrizedLinks
