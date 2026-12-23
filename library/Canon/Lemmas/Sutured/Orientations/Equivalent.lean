/-
Equivalent systems of orientations differ at the generators.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.GeneratorSigns
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.Sutured.OrientationChange
import Canon.Lemmas.Sutured.Orientations.FramedTori
import Canon.Lemmas.Sutured.Orientations.JoiningPaths

/-!
# Equivalent systems of orientations

The ratio of two coherent systems over the classes of disks is multiplicative.  If it is one on
all periodic classes, then on a class from `x` to `y` it is the product of the ratios on any
classes to `x` and to `y` from a chosen generator joined to both.  So equivalent systems on a
balanced diagram differ by signs of the generators and give isomorphic homology.

## Main results

* `FloerAnalysis.Orientation.exists_differsAtGenerators`: a multiplicative ratio that is one on
  periodic classes comes from signs of the generators.
* `Sutured.SurfaceFloerData.exists_hasSignRatio`: two systems have one ratio over each class.
* `Sutured.SurfaceFloerData.hasSignRatio_juxtapose`: the ratio is multiplicative.
* `Sutured.SurfaceFloerData.AreEquivalentOrientations.exists_differsAtGenerators`
* `Sutured.SurfaceFloerData.AreEquivalentOrientations.nonempty_homology_equiv`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o o' : CoherentOrientation 𝒥 Tα Tβ}

/-- **Signs of the generators from a ratio.**  If the ratio of two systems exists on every class,
is unique and multiplicative and is one on every class from a generator to itself, the systems
differ at the generators. -/
theorem exists_differsAtGenerators
    (hinv : ∀ x y : ↥(Tα ∩ Tβ), Nonempty (WhitneyClass Tα Tβ (x : X) y) →
      Nonempty (WhitneyClass Tα Tβ (y : X) x))
    (hratio : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y),
      ∃ ε : ℤˣ, HasSignRatio o o' φ ε)
    (huniq : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ε ε' : ℤˣ),
      HasSignRatio o o' φ ε → HasSignRatio o o' φ ε' → ε = ε')
    (hmul : ∀ (x y z : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z) (ε ε' : ℤˣ), HasSignRatio o o' φ ε →
        HasSignRatio o o' φ' ε' → HasSignRatio o o' (juxtapose φ φ') (ε * ε'))
    (hper : ∀ (x : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) x), HasSignRatio o o' φ 1) :
    ∃ f : ↥(Tα ∩ Tβ) → ℤˣ, DiffersAtGenerators o o' f :=
  let ⟨f, hf⟩ := exists_generatorSigns (H := fun _ _ φ ε => HasSignRatio o o' φ ε) hinv hratio huniq
    hmul hper
  ⟨f, fun _ _ φ J r b hJ hr hb => hf φ J r hJ hr b hb⟩

end FloerAnalysis.Orientation

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- Along every deformation of the operators of a balanced diagram there are framings and a
transported sign. -/
theorem hasTransports :
    HasTransports T.paths (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) := by
  intro x y φ J r hJ hJc hr
  obtain ⟨F, hF⟩ := D.exists_framedTori
  obtain ⟨h0, hr0⟩ := hJ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨h1, hr1⟩ := hJ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨b, hb⟩ := (isTamedPath h0).exists_framing hF hr0
  obtain ⟨b', hb'⟩ := (isTamedPath h1).exists_framing hF hr1
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF
    (fun τ hτ => ⟨isTamedPath (hJ τ hτ).1, (hJ τ hτ).2⟩) hJc hr b b'
  exact ⟨b, b', σ, hb, hb', hσ⟩

/-- The tori of a balanced diagram have flat charts. -/
theorem hasFlatCharts (D : BalancedDiagram γ) [Nonempty D.Surface] :
    HasFlatCharts (d := D.size) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
  hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp

/-- **The ratio over a class** of two coherent systems of a balanced diagram. -/
theorem exists_hasSignRatio (or or' : T.Orientations) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    ∃ ε : ℤˣ, HasSignRatio or or' φ ε :=
  FloerAnalysis.Orientation.exists_hasSignRatio (hasFlatCharts D) hasTransports
    (fun _ hJ => (isTamedPath hJ).1) (fun _ h₀ _ h₁ => exists_joiningPath h₀ h₁) or or' φ

/-- A class has one ratio. -/
theorem hasSignRatio_unique {or or' : T.Orientations} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {ε ε' : ℤˣ} (h : HasSignRatio or or' φ ε) (h' : HasSignRatio or or' φ ε') : ε = ε' := by
  obtain ⟨F, hF⟩ := D.exists_framedTori
  obtain ⟨J, hJ, -⟩ := T.exists_path_eq_I
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts D) hF x.2 y.2 φ 0
  obtain ⟨b, hb⟩ := (isTamedPath hJ).exists_framing hF hr
  exact (h J r hJ hr).unique (h' J r hJ hr) hJ hr hb

/-- **The ratio is multiplicative.** -/
theorem hasSignRatio_juxtapose {or or' : T.Orientations} {x y z : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z}
    {ε ε' : ℤˣ} (h : HasSignRatio or or' φ ε) (h' : HasSignRatio or or' φ' ε') :
    HasSignRatio or or' (juxtapose φ φ') (ε * ε') := by
  obtain ⟨F, hF⟩ := D.exists_framedTori
  obtain ⟨J, hJ, hi⟩ := T.exists_path_eq_I
  exact FloerAnalysis.Orientation.hasSignRatio_juxtapose (hasFlatCharts D) hF hJ
    (fun s _ => hi s) (exists_hasSignRatio or or' _) h h'

variable {or or' : T.Orientations}

/-- **Equivalent systems differ at the generators.** -/
theorem AreEquivalentOrientations.exists_differsAtGenerators
    (h : T.AreEquivalentOrientations or or') :
    ∃ f : D.Generator → ℤˣ, DiffersAtGenerators or or' f :=
  FloerAnalysis.Orientation.exists_differsAtGenerators
    (fun x y ⟨φ⟩ => ⟨(exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 y.2 φ).choose⟩)
    (fun _ _ φ => exists_hasSignRatio or or' φ)
    (fun _ _ _ _ _ hε hε' => hasSignRatio_unique hε hε')
    (fun _ _ _ _ _ _ _ hε hε' => hasSignRatio_juxtapose hε hε')
    fun x φ J r hJ hr b hb => by rw [Units.val_one, one_mul]; exact (h x φ J r b hJ hr hb).symm

/-- **Equivalent systems give isomorphic homology**, for every path and set of generators. -/
theorem AreEquivalentOrientations.nonempty_homology_equiv
    (h : T.AreEquivalentOrientations or or') (J : T.Path) (G : Set D.Generator) :
    Nonempty (T.homology J or G ≃+ T.homology J or' G) :=
  let ⟨_, hf⟩ := h.exists_differsAtGenerators
  T.nonempty_homology_equiv_of_differsAtGenerators hf J G

end Sutured.SurfaceFloerData

end
