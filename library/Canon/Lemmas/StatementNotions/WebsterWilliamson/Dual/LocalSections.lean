import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Represents

/-!
# The sections of a locally constant sheaf near a point

Let the members of a projective system of sheaves be constant over a closed subset near a point.
Then finitely many of their stalks lift to sections on one neighbourhood, in a compatible way, and
these represent all sections near the closed subset.

## Main definitions and results

* `WebsterWilliamson.IsCompatible σ`: maps to the sections that are compatible with the restriction
  to smaller levels.
* `WebsterWilliamson.exists_isCompatible`, `WebsterWilliamson.exists_representsOver`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

/-- A geometric point has étale neighbourhoods over every open subset that contains it. -/
theorem QuotientStack.GeometricPoint.exists_range_subset {k : Type}
    [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]
    (P : GeometricPoint S F) {U : Set (PrimeSpectrum P.scheme.ring)} (hU : IsOpen U)
    (hP : P.prime ∈ U) : ∃ (Q : GeometricPoint S F) (a : Q ⟶ P),
      Set.range (Weil.spectrumMap a.1) ⊆ U := by
  obtain ⟨_, ⟨d, rfl⟩, hd, hd'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hU
  obtain ⟨Q, a, ha⟩ := P.exists_isUnit (d := d) hd
  refine ⟨Q, a, (Set.range_subset_iff.2 fun T ↦ ?_).trans hd'⟩
  exact fun h ↦ T.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- The inverse image of the zeros of `Z` is the set of the zeros of `Z`. -/
theorem spectrumMap_mem_locus {p q : LisseEtale S F} (f : p ⟶ q) {Z : Set (SemiInvariant S)}
    {T : PrimeSpectrum p.ring} :
    Weil.spectrumMap f T ∈ (q.toChart 0).locus Z ↔ T ∈ (p.toChart 0).locus Z :=
  Chart.comap_mem_locus Z (f := chartMap (m := 0) (n := 0) f le_rfl)

section Sections

variable {G : Charts.WeilSheaf S F R} {p : LisseEtale S F} {N M : ℕᵒᵖ ⥤ ModuleCat.{0} R} {n : ℕ}

/-- Maps from the modules of a projective system to the sections of a sheaf on the charts of a
scheme are compatible with the maps between the levels. -/
def IsCompatible (σ : ∀ i ≤ n, N.obj (op i) ⟶ G.obj.obj (op (p.toChart i))) : Prop :=
  ∀ i j (h : i ≤ j) (h' : j ≤ n), N.map (homOfLE h).op ≫ σ i (h.trans h') =
    σ j h' ≫ G.obj.map (chartMap (𝟙 p) h).op

variable {σ : ∀ i ≤ n, N.obj (op i) ⟶ G.obj.obj (op (p.toChart i))}

/-- Compatible maps to the sections on a scheme give compatible maps to those on a scheme over
it. -/
theorem IsCompatible.comp_map (hσ : IsCompatible σ) {q : LisseEtale S F} (g : q ⟶ p) :
    IsCompatible (G := G) (p := q) fun i h ↦ σ i h ≫ (levelSheaf G i).obj.map g.op := by
  intro i j h h'
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (hσ i j h h')).trans
    ((Category.assoc ..).trans (Eq.trans ?_ (Category.assoc ..).symm)))
  exact congrArg (σ j h' ≫ ·) (((levelSystem G).map (homOfLE h).op).hom.naturality g.op).symm

theorem IsCompatible.map_comp (hσ : IsCompatible σ) (ψ : M ⟶ N) :
    IsCompatible fun i h ↦ ψ.app (op i) ≫ σ i h := fun i j h h' ↦ by
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (ψ.naturality (homOfLE h).op)).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (hσ i j h h')).trans (Category.assoc ..).symm)))

variable (G) in
/-- Finitely many stalks have compatible maps to the sections on a neighbourhood. -/
theorem exists_isCompatible (P : GeometricPoint S F) (n : ℕ)
    [∀ i, Module.FinitePresentation R
      (P.toPoint.sheafFiber.obj (levelSheaf G i) : ModuleCat.{0} R)] :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P) (σ : ∀ i ≤ n,
      (levelSystem G ⋙ P.toPoint.sheafFiber).obj (op i) ⟶ G.obj.obj (op (Q.scheme.toChart i))),
      (∀ i h, σ i h ≫ germ (levelSheaf G i) a = 𝟙 _) ∧ IsCompatible σ := by
  let v : Fin (n + 1) ⥤ ℕ := Fin.val_strictMono.monotone.functor
  let X : (Fin (n + 1))ᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
    v.op ⋙ levelSystem G
  have (j : (Fin (n + 1))ᵒᵖ) :
      Module.FinitePresentation R (P.toPoint.sheafFiber.obj (X.obj j) : ModuleCat.{0} R) :=
    inferInstanceAs (Module.FinitePresentation R (P.toPoint.sheafFiber.obj (levelSheaf G _) : _))
  obtain ⟨Q, a, τ, hτ⟩ := exists_section (P := P) X
  exact ⟨Q, a, fun i h ↦ τ.app (op ⟨i, Nat.lt_succ_of_le h⟩),
    fun i h ↦ congr(($hτ).app (op ⟨i, Nat.lt_succ_of_le h⟩)), fun i j h h' ↦
      τ.naturality (homOfLE (show (⟨i, Nat.lt_succ_of_le (h.trans h')⟩ : Fin (n + 1)) ≤
        ⟨j, Nat.lt_succ_of_le h'⟩ from h)).op⟩

variable [IsNoetherianRing R] {D U : Set (PrimeSpectrum p.ring)}

/-- Near a point where a sheaf is constant over a closed subset, the stalks have compatible maps to
the sections that represent the sections near the subset. -/
theorem exists_representsOver (hD : IsClosed D) (hU : IsOpen U)
    (hG : ∀ i, IsConstantOver (D ∩ U) (levelSheaf G i)) {P : GeometricPoint S F}
    {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ D ∩ U) (n : ℕ) :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P) (σ : ∀ i ≤ n,
      (levelSystem G ⋙ P.toPoint.sheafFiber).obj (op i) ⟶ G.obj.obj (op (Q.scheme.toChart i))),
      (∀ i h, σ i h ≫ germ (levelSheaf G i) a = 𝟙 _) ∧ IsCompatible σ ∧
      ∀ i h, RepresentsOver (levelSheaf G i) (Weil.spectrumMap (a.1 ≫ f) ⁻¹' D) (σ i h) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have (i : ℕ) :
      Module.FinitePresentation R (P.toPoint.sheafFiber.obj (levelSheaf G i) : ModuleCat.{0} R) :=
    have := (hG i P f hf hP).1
    Module.finitePresentation_of_finite R _
  obtain ⟨Q, a, τ, hτ, hτ'⟩ := exists_isCompatible G P n
  choose Q' b hb using fun j : Fin (n + 1) ↦ (hG j).exists_isIso hf hP a
    (σ := τ j (Nat.le_of_lt_succ j.2)) (hτ _ _)
  obtain ⟨Q₁, e, he⟩ := exists_common_neighbourhood b
  choose c hc using he
  obtain ⟨Q₂, d, hd⟩ := Q₁.exists_range_subset
    (hU.preimage (Weil.spectrumMap ((e ≫ a).1 ≫ f)).continuous) (by
      change Weil.spectrumMap ((e ≫ a).1 ≫ f) Q₁.prime ∈ U
      rw [spectrumMap_prime]
      exact hP.2)
  let σ (i : ℕ) (h : i ≤ n) : P.toPoint.sheafFiber.obj (levelSheaf G i) ⟶
      G.obj.obj (op (Q₂.scheme.toChart i)) := τ i h ≫ (levelSheaf G i).obj.map (d ≫ e).1.op
  refine ⟨Q₂, (d ≫ e) ≫ a, σ, fun i h ↦ ?_, hτ'.comp_map (d ≫ e).1, fun i h ↦ ?_⟩
  · exact (Category.assoc ..).trans
      ((congrArg (τ i h ≫ ·) (map_comp_germ (d ≫ e) a)).trans (hτ i h))
  · refine representsOver_of_isIso (hD.preimage (Weil.spectrumMap _).continuous) fun P' g hg ↦ ?_
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le h⟩
    have h₁ : (c j).1 ≫ (b j).1 = e.1 := congrArg Subtype.val (hc j)
    have h₂ : (g ≫ d.1 ≫ (c j).1) ≫ (b j).1 = g ≫ (d ≫ e).1 := by
      rw [Category.assoc, Category.assoc, h₁]
      rfl
    have h₃ := hb j P' (g ≫ d.1 ≫ (c j).1) (by
      rw [← Category.assoc, h₂, Category.assoc]
      exact ⟨hg, hd ⟨Weil.spectrumMap g P'.prime, rfl⟩⟩)
    rw [h₂, valueTrans_comp] at h₃
    exact (congrArg IsIso (Category.assoc (τ i h) ((levelSheaf G i).obj.map (d ≫ e).1.op)
      ((valueTrans g).app (levelSheaf G i)))).mpr h₃

end Sections

end WebsterWilliamson
