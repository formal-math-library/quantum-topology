/-
The discs that avoid the basepoint persist at nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Counts
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels

/-!
# Discs that avoid the basepoint at nearby paths

On a diagram with one basepoint let the classes between the generators of a closed set have an
antichain of domains, as for all generators of an admissible diagram.  Let the discs of low index of
a path between these generators be regular.  Then eventually nearby paths have as many
unparametrised discs as it in every class of index one that avoids the basepoint, and what holds
eventually for each of these classes holds for all of them at once.

## Main results

* `RefinedNotions.SignedNaturality.eventually_finite_and_ncard_eq`: the number of discs of a class.
* `RefinedNotions.SignedNaturality.eventually_forall_of_avoiding`: all classes.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} (A : AnalyticData D) {S : Set D.Generator}

/-- **Finitely many domains.**  The classes of one index between two generators of `S` that avoid
the basepoint and are not negative at the marked points have finitely many exponents there. -/
theorem finite_exponent_of_avoiding (hk : D.k = 1) (m : Fin D.k)
    (hanti : FlavourLevels.HasDomainAntichain D S) {l : ℕ} {w : Fin l → D.Surface}
    (hw : range w = A.marked) {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) (μ : ℤ) :
    {k | ∃ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 ∧
      (∀ i a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ a → 0 ≤ a) ∧
      exponent D.lower D.upper w φ = k}.Finite := by
  refine Set.Finite.of_finite_image (f := fun k : Fin l →₀ ℕ => ⇑k) ?_ DFunLike.coe_injective.injOn
  refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
  rintro _ ⟨_, ⟨φ, hμ, hm, hpos, rfl⟩, rfl⟩ _ ⟨_, ⟨φ', hμ', hm', hpos', rfl⟩, rfl⟩ hne hle
  exact hne (congrArg (fun k : Fin l →₀ ℕ => ⇑k)
    (A.exponent_eq_of_le hk m hw hanti hx hy hμ hμ' hpos hpos' hm hm' hle))

variable {A} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀)

include H hF hWV hJ₀ hk hp hp' hS hreg

/-- **The count of one class persists.**  A class of index one from a generator of `S` has finitely
many unparametrised discs for the limit path, and eventually nearby paths have as many. -/
theorem eventually_finite_and_ncard_eq {x y : D.Generator} (hx : x ∈ S)
    {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    ∀ᶠ i in l, (Orbits D.lower D.upper J₀ φ).Finite ∧ (Orbits D.lower D.upper (J i) φ).Finite ∧
      (Orbits D.lower D.upper (J i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  have hnc : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  obtain ⟨m, w, hw⟩ := A.exists_range_eq_marked
  refine H.eventually_ncard_eq_of_compact hJ₀ hp hp' hμ (fun u hu => hreg x hx y (hS x hx y ⟨φ⟩) φ
    1 hμ le_rfl u hu (hnc u hu)) fun i hi u hu => ?_
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, -, hv, hlim⟩ := H.exists_tendsto_translate_of_exponent hF hWV
    hJ₀ hk hp hp' hS hreg hw hx hi (φ := fun _ => φ) (μ := fun _ => 1) (fun _ => hμ)
    (fun _ => le_rfl) (fun _ => rfl) hu fun n => hnc _ (hu n)
  obtain rfl := hψ 0
  exact ⟨σ, v, v₀, hσ, hv₀, hv, hlim⟩

/-- **One class.**  Classes of index one that avoid the basepoint and have discs of nearby paths
that tend to the limit path are infinitely often the same. -/
theorem exists_strictMono_eq (m : Fin D.k) (hanti : FlavourLevels.HasDomainAntichain D S)
    {x y : D.Generator} (hx : x ∈ S) {j : ℕ → ι} (hj : Tendsto j atTop l)
    {φ : ℕ → Cls D.lower D.upper x y}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 1)
    (hm : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) (φ n) 0)
    (hne : ∀ n, (Orbits D.lower D.upper (J (j n)) (φ n)).Nonempty) :
    ∃ (ψ : Cls D.lower D.upper x y) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ n, φ (σ n) = ψ := by
  choose O u hu _ using hne
  obtain ⟨q, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hfin := finite_exponent_of_avoiding A hk m hanti hw hx (hS x hx y ⟨φ 0⟩) 1
  have hmem : ∀ᶠ n in atTop, exponent D.lower D.upper w (φ n) ∈
      {k | ∃ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 ∧
        (∀ i a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ a → 0 ≤ a) ∧
        exponent D.lower D.upper w φ = k} := by
    filter_upwards [hj.eventually (H.eventually_nonneg_domain hF hWV)] with n hn
    obtain ⟨f, hf, hf0⟩ := hn x y _ _ (hu n)
    exact ⟨φ n, hμ n, hm n, fun j a ha => (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j), rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn, hn'⟩ := (hmem.and (hfin.eventually_all.2 fun k _ => hcon k)).exists
    exact hn' _ hn rfl
  obtain ⟨ρ, hρ, hρk⟩ := extraction_of_frequently_atTop hk'
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := H.exists_tendsto_translate_of_exponent hF hWV hJ₀ hk hp hp' hS
    hreg hw hx (hj.comp hρ.tendsto_atTop) (fun n => hμ (ρ n)) (fun _ => le_rfl) hρk
    (fun n => hu (ρ n)) fun n => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex (φ (ρ n))).unique hν (hμ (ρ n)))
      (hu (ρ n)).2.choose (hu (ρ n)).2.choose_spec.1
  exact ⟨ψ, ρ ∘ σ, hρ.comp hσ, fun n => (hψ n)⟩

/-- Classes of index one that avoid the basepoint, each with a disc of the limit path or of a nearby
path, have discs of nearby paths. -/
theorem exists_tendsto_nonempty {x y : D.Generator} (hx : x ∈ S) {i : ℕ → ι}
    (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 1)
    (h : ∀ n, (Orbits D.lower D.upper (J (i n)) (φ n)).Nonempty ∨
      (Orbits D.lower D.upper J₀ (φ n)).Nonempty) :
    ∃ j : ℕ → ι, Tendsto j atTop l ∧ ∀ n, (Orbits D.lower D.upper (J (j n)) (φ n)).Nonempty := by
  have hl : l.NeBot := hi.neBot
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  have hnon : ∀ n, ∃ j, (j ∈ b n ∨ j = i n) ∧ (Orbits D.lower D.upper (J j) (φ n)).Nonempty := by
    intro n
    rcases h n with hn | h₀
    · exact ⟨i n, Or.inr rfl, hn⟩
    obtain ⟨j, ⟨hfin, -, hj⟩, hjb⟩ := ((eventually_finite_and_ncard_eq H hF hWV hJ₀ hk hp hp' hS
      hreg hx (hμ n)).and (hb.mem n)).exists
    exact ⟨j, Or.inl hjb, nonempty_of_ncard_ne_zero (hj ▸ (ncard_pos hfin).2 h₀ |>.ne')⟩
  choose j hj hjne using hnon
  refine ⟨j, hb.toHasBasis.tendsto_right_iff.2 fun m _ => ?_, hjne⟩
  filter_upwards [hi.eventually (hb.mem m), eventually_ge_atTop m] with n hn hmn
  rcases hj n with h | h
  exacts [hb.antitone hmn h, h ▸ hn]

/-- **All classes at once.**  What holds eventually for each class of index one that avoids the
basepoint, and for all classes without discs, holds eventually for all of them. -/
theorem eventually_forall_of_avoiding (m : Fin D.k) (hanti : FlavourLevels.HasDomainAntichain D S)
    {x y : D.Generator} (hx : x ∈ S) {Q : ι → Cls D.lower D.upper x y → Prop}
    (hQ : ∀ φ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 → ∀ᶠ i in l, Q i φ)
    (hQ' : ∀ i φ, Orbits D.lower D.upper (J i) φ = ∅ → Orbits D.lower D.upper J₀ φ = ∅ → Q i φ) :
    ∀ᶠ i in l, ∀ φ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 → Q i φ := by
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hm hne using hbad
  obtain ⟨j, hj, hjne⟩ := exists_tendsto_nonempty H hF hWV hJ₀ hk hp hp' hS hreg hx hi hμ fun n =>
    or_iff_not_imp_left.2 fun hn => nonempty_iff_ne_empty.2 fun h₀ =>
      hne n (hQ' _ _ (not_nonempty_iff_eq_empty.1 hn) h₀)
  obtain ⟨ψ, σ, hσ, hψ⟩ := exists_strictMono_eq H hF hWV hJ₀ hk hp hp' hS hreg m hanti hx hj hμ hm
    hjne
  obtain ⟨n, hn⟩ := ((hi.comp hσ.tendsto_atTop).eventually
    (hQ ψ (hψ 0 ▸ hμ (σ 0)) (hψ 0 ▸ hm (σ 0)))).exists
  exact hne (σ n) ((hψ n).symm ▸ hn)

end RefinedNotions.SignedNaturality
