import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeEtale

/-!
# The constant sheaf at the origin of the affine line

On the lisse-étale site, the constant sheaf at the origin of the affine line vanishes near the other
points, but not at the origin.

## Main results

* `WebsterWilliamson.QuotientStack.exists_notMem`
* `WebsterWilliamson.QuotientStack.exists_closedSheaf_map_eq_zero`
* `WebsterWilliamson.QuotientStack.map_one_ne_zero`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {c : SemiInvariant S}

instance {p : Chart S F} [hp : IsDomain p.ring] : IsDomain (p.scheme 0).ring := hp

/-- If a function on a chart is not invertible, then it vanishes at a point. -/
theorem exists_mem {p : Chart S F} (h : ¬ IsUnit (c.value p.point)) :
    ∃ P : PrimeSpectrum (p.scheme 0).ring, c.value (p.scheme 0).point ∈ P.asIdeal :=
  have ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits h
  ⟨⟨I, hI.isPrime⟩, h⟩

/-- If a function is not zero on an irreducible chart, then every étale neighbourhood of a point has
a point where the function does not vanish. -/
theorem exists_notMem {p : Chart S F} [hp : IsDomain p.ring] (hc : c.value p.point ≠ 0)
    {q : LisseEtale S F} {f : q ⟶ p.scheme 0} (hf : IsEtale f) (Q : PrimeSpectrum q.ring) :
    ∃ T : PrimeSpectrum q.ring, c.value q.point ∉ T.asIdeal := by
  have : IsDomain ((p.scheme 0).toChart 1).ring := hp
  obtain ⟨T, hT⟩ := exists_notMem_locus (p := (p.scheme 0).toChart 1) hc (isEtale_chartMap hf) Q
  exact ⟨T, fun h ↦ hT (by rintro _ rfl; exact h)⟩

theorem mem_comap_iff {p q : LisseEtale S F} (f : q ⟶ p) (Q : PrimeSpectrum q.ring) :
    c.value p.point ∈ (Q.comap f.algHom.toRingHom).asIdeal ↔ c.value q.point ∈ Q.asIdeal := by
  have h := Chart.comap_mem_locus {c} (f := chartMap f (le_refl 1)) (P := Q)
  exact ⟨fun hQ ↦ h.1 (by rintro _ rfl; exact hQ) _ rfl,
    fun hQ ↦ h.2 (by rintro _ rfl; exact hQ) _ rfl⟩

section

variable {R : Type} [CommRing R] {M : WeilSheaf S F R} {p : LisseEtale S F} {i : ℕ}

/-- The sections on a chart of level `i` are the sections of the `i`-th sheaf. -/
def ofChart (s : M.obj.obj (op (p.toChart i))) : (levelSheaf M i).obj.obj (op p) := s

theorem map_ofChart_ne_zero {q : LisseEtale S F} {f : q ⟶ p} {s : M.obj.obj (op (p.toChart i))}
    (h : M.obj.map (chartMap f (le_refl i)).op s ≠ 0) :
    (levelSheaf M i).obj.map f.op (ofChart s) ≠ 0 := h

/-- The sections of a sheaf on the charts vanish near a point of a scheme over the quotient stack,
if they vanish on étale charts. -/
theorem exists_levelSheaf_map_eq_zero {P : PrimeSpectrum p.ring}
    (h : ∀ s : M.obj.obj (op (p.toChart i)), ∃ (q : Chart S F) (f : q ⟶ p.toChart i),
      Chart.IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        M.obj.map f.op s = 0) (s : (levelSheaf M i).obj.obj (op p)) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (levelSheaf M i).obj.map f.op s = 0 := by
  obtain ⟨q, f, hf, hP, h⟩ := h s
  obtain ⟨q', f', e, hf', -, he, hP'⟩ := exists_scheme hf
  refine ⟨q', f', hf', hP' hP, ?_⟩
  have h' : M.obj.map (chartMap f' le_rfl).op s = M.obj.map e.hom.op (M.obj.map f.op s) :=
    (congrArg (fun f ↦ M.obj.map f.op s) he.symm).trans congr($(M.obj.map_comp f.op e.hom.op) s)
  exact h'.trans ((congrArg (M.obj.map e.hom.op) h).trans (map_zero _))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {p : LisseEtale S F}

variable (F ℓ c) in
/-- The first member of the constant `ℓ`-adic sheaf on the zeros of a function. -/
abbrev closedSheaf : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  levelSheaf (Charts.constantSheaf F ℓ {c} 0) 1

variable (ℓ c p) in
/-- The constant section with the value one. -/
def one : (closedSheaf F c ℓ).obj.obj (op p) :=
  ofChart (constantOne F ℓ {c} 0 (p.toChart 1))

/-- The sections vanish near the points where the function does not vanish. -/
theorem exists_closedSheaf_map_eq_zero {P : PrimeSpectrum p.ring}
    (hP : c.value p.point ∉ P.asIdeal) (s : (closedSheaf F c ℓ).obj.obj (op p)) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (closedSheaf F c ℓ).obj.map f.op s = 0 :=
  exists_levelSheaf_map_eq_zero
    (exists_map_eq_zero_of_notMem (Z := {c}) fun h ↦ hP (h _ rfl)) s

/-- The constant section with the value one does not vanish near a point where the function
vanishes. -/
theorem map_one_ne_zero {q : LisseEtale S F} {f : q ⟶ p} (hf : IsEtale f) {Q : PrimeSpectrum q.ring}
    (hQ : c.value q.point ∈ Q.asIdeal) : (closedSheaf F c ℓ).obj.map f.op (one c ℓ p) ≠ 0 :=
  map_ofChart_ne_zero (map_constantOne_ne_zero (p := p.toChart 1) one_ne_zero (isEtale_chartMap hf)
    ⟨Q, by rintro _ rfl; exact hQ⟩)

end WebsterWilliamson.QuotientStack
