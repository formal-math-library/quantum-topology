import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.Contraction.RootedCommonPoints
import Canon.Lemmas.MainEquivalence.Contraction.SmallerCharts
import Canon.MainEquivalence.SplitTower

/-!
# Towers of open parts of gerbes of square roots

A tower of open parts of a prestack gives one of each gerbe of square roots. The dimension of the
common points of its charts grows by at most two.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsSplitStep.squareRootGerbe`
* `DerivedGeometry.ClassicalPrestack.IsPrincipalStep.squareRootGerbe`
* `DerivedGeometry.ClassicalPrestack.IsSplitTower.squareRootGerbe`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation (IsRootedPoint)

namespace DerivedGeometry.ClassicalPrestack

/-- **Principal steps of gerbes of square roots.** -/
theorem IsPrincipalStep.squareRootGerbe {k : Type u} [CommRing k] {X : ClassicalPrestack k} {N : ℕ}
    {U U' : ObjectProperty X.obj}
    (h : X.IsPrincipalStep N U U') (L : StackLine X) :
    (LanglandsStatement.squareRootGerbe L).IsPrincipalStep N
      (fun P : SquareRootPoint L ↦ U P.point) fun P : SquareRootPoint L ↦ U' P.point := by
  intro (P : SquareRootPoint L) hP p
  have : Algebra.FiniteType k (X.p.obj P.point) := hP
  obtain ⟨y, g, hs, ⟨q, hq⟩, f, hf⟩ := h P.point p
  obtain ⟨Q, m, e, hm⟩ := (LanglandsStatement.squareRootGerbe L).exists_lift_iso P (X.p.map g)
  obtain ⟨χ, hχ, -⟩ := X.exists_factor g (SquareRootPoint.Hom.point m) e.hom hm
  let e' := (CommAlgCat.algEquivOfIso e).toRingEquiv
  refine ⟨Q, m, ?_, ?_, fun i ↦ e.hom.hom (f i), fun (Z : SquareRootPoint L) t ↦ ?_⟩
  · rw [hm]
    exact hs.comp (.of_bijective e'.bijective)
  · rw [hm]
    obtain ⟨q, rfl⟩ := (PrimeSpectrum.comapEquiv e').symm.surjective q
    exact ⟨_, hq⟩
  · have h := hf Z.point (χ ≫ t.point)
    rw [Functor.map_comp, hχ] at h
    exact h

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- **Split steps of gerbes of square roots.** -/
theorem IsSplitStep.squareRootGerbe {r : ℕ} {U U' : ObjectProperty X.obj}
    (h : X.IsSplitStep r U U') (hU' : X.IsOpenPart U') (L : StackLine X) :
    (LanglandsStatement.squareRootGerbe L).IsSplitStep (r + 2)
      (fun P : SquareRootPoint L ↦ U P.point) fun P : SquareRootPoint L ↦ U' P.point where
  le P hP := h.le _ hP
  exists_charts := by
    obtain ⟨𝒞, h₁, h₂, h₃⟩ := h.exists_charts
    let R (c : X.ContractingChart)
        (e : (LanglandsStatement.squareRootGerbe L).ContractingChart) : Prop :=
      ∃ (d : X.ContractingChart) (ω : L.module d.point)
        (e₀ : (LanglandsStatement.squareRootGerbe L).ContractingChart)
        (m : d.point ⟶ SquareRootPoint.point (L := L) e₀.point)
        (δ : SquareRootPoint.root (L := L) e₀.point), d.IsSmaller c ∧
        Submodule.span (X.p.obj d.point) {ω} = ⊤ ∧ IsRootedPoint m δ ∧
        e₀.zeroIdeal = d.zeroIdeal.map (X.p.map m).hom ∧ e.IsSmaller e₀
    refine ⟨{e | (let _ := e.commRing; let _ := e.algebra;
      ∃ n, Nonempty (CoordinateSystem k e.base (Fin n))) ∧ ∃ c ∈ 𝒞, R c e},
      fun e ⟨hn, c, hc, d, ω, e₀, m, δ, ⟨⟨g, hg⟩, _⟩, _, _, hm, ⟨⟨g', hg'⟩, _⟩⟩ ↦
        ⟨?_, ?_, hn⟩, ?_, ?_⟩
    · exact hU'.of_hom (g ≫ m ≫ SquareRootPoint.Hom.point g') (h₁ c hc).1
    · intro (Q : SquareRootPoint L) f
      have h := (h₁ c hc).2.1 Q.point (g ≫ m ≫ (SquareRootPoint.Hom.point g' ≫
        SquareRootPoint.Hom.point f))
      rw [map_comp_eq, ← hg, map_comp_eq, ← hm] at h
      rw [hg']
      exact h.trans (iff_of_eq (congrArg (· = ⊤)
        (map_comp_eq (X := LanglandsStatement.squareRootGerbe L) g' f e₀.zeroIdeal)))
    · intro (P : SquareRootPoint L) hP hP' hP''
      obtain ⟨c, hc, ⟨f⟩⟩ := h₂ P.point hP hP' hP''
      obtain ⟨d, hd, hdom, ⟨ω, hω⟩, ⟨f⟩⟩ := ContractingChart.exists_isSmaller_generator (X := X)
        (x := P.point) hP f L
      obtain ⟨e₀, m, δ, hδ, hm⟩ := d.exists_squareRoot hdom hω
      have : IsLocalRing (X.p.obj P.point) := (RingEquiv.ofBijective _ hP).isLocalRing
      obtain ⟨ε, hε⟩ := P.exists_span_root_eq_top
      obtain ⟨g, -⟩ := hδ.existsUnique f ε hε
      obtain ⟨e, he, hn, hf⟩ := ContractingChart.exists_isSmaller_coordinateSystem
        (X := LanglandsStatement.squareRootGerbe L) hP g
      exact ⟨e, ⟨hn, c, hc, d, ω, e₀, m, δ, hd, hω, hδ, hm, he⟩, hf⟩
    · rintro e ⟨-, c, hc, d, ω, e₀, m, δ, hd, hω, hδ, hm, he⟩
        e' ⟨-, c', hc', d', ω', e₀', m', δ', hd', hω', hδ', hm', he'⟩
      obtain ⟨p, hp⟩ := h₃ c hc c' hc'
      obtain ⟨p₁, hp₁⟩ := hd.exists_commonPoint₂ hd' p
      obtain ⟨q, hq⟩ := p₁.exists_squareRoot hω hω' hδ hm hδ' hm'
      obtain ⟨q₁, hq₁⟩ := he.exists_commonPoint₂ he' q
      exact ⟨q₁, hq₁.trans (hq.trans (add_le_add_left (hp₁.trans hp) 2))⟩

/-- **Towers of open parts of gerbes of square roots.** -/
theorem IsSplitTower.squareRootGerbe {N r : ℕ} {U : ℕ → ObjectProperty X.obj}
    (h : X.IsSplitTower N r U) (L : StackLine X) :
    (LanglandsStatement.squareRootGerbe L).IsSplitTower N (r + 2)
      fun m (P : SquareRootPoint L) ↦ U m P.point where
  isOpenPart m := (h.isOpenPart m).squareRootGerbe L
  isQuasiCompactPart m := (h.isQuasiCompactPart m).squareRootGerbe (h.isOpenPart m) L
  isSplitStep m := (h.isSplitStep m).squareRootGerbe (h.isOpenPart (m + 1)) L
  isPrincipalStep m := (h.isPrincipalStep m).squareRootGerbe L
  not_mem P := h.not_mem (SquareRootPoint.point (L := L) P)
  exists_mem P := h.exists_mem (SquareRootPoint.point (L := L) P)

end DerivedGeometry.ClassicalPrestack
