/-
The potentials by which the counts of discs and triangles change with the basepoint.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.NegativeDefiniteFilling.BasepointChange

/-!
# Potentials of a second basepoint

Let `z` and `z'` be two points off the curves.  The difference `n_z - n_z'` of classes of discs
is additive under juxtaposition, and it vanishes on the loops when every periodic domain that
vanishes at `z` vanishes at `z'`, as when there are none but zero.  It is then `f y - f x` for a
function `f` of the generators.  On classes of triangles that
differ by discs it is `g v - f x`, with `g` such a function for the third pair.  So the counts at
`z'` are those at `z` renumbered by `f` and `g`.  When a single circle separates `z'` from `z`, a
triply periodic domain takes at `z'` its coefficient at that circle (Ozsváth and Szabó,
Lemma 2.19).

## Main definitions

* `FloerAnalysis.BasepointChange.IsPotential`: the difference is `f y - f x`.
* `FloerAnalysis.BasepointChange.IsTrianglePotential`: the difference is `g v - f x`.
* `FloerAnalysis.BasepointChange.DifferByDiscs`: classes of triangles that differ by discs.
* `FloerAnalysis.BasepointChange.selectedLevelCount`: the triangles of selected classes.

## Main results

* `FloerAnalysis.BasepointChange.exists_isPotential`,
  `FloerAnalysis.BasepointChange.exists_isTrianglePotential`: potentials exist.
* `FloerAnalysis.BasepointChange.levelCount_eq_rebaseCoeff`,
  `FloerAnalysis.BasepointChange.selectedLevelCount_eq_rebaseCoeff`: the counts.
* `FloerAnalysis.BasepointChange.eq_coefficient_of_separated`: periodic domains at `z'`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.WhitneyPath

noncomputable section

namespace FloerAnalysis.BasepointChange

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Discs

variable (a b : Fin d → Set S) (z z' : S)

/-- The loops of classes at `x` have equal multiplicities at the two points. -/
def HasBalancedLoops (x : SymmetricProductSpace S d) : Prop :=
  ∀ (φ : WhitneyClass (torus a) (torus b) x x) (n n' : ℤ),
    IsClassMultiplicity a b z φ n → IsClassMultiplicity a b z' φ n' → n = n'

/-- On the classes between the points of `G` the multiplicity at `z` less that at `z'` is
`f y - f x`. -/
def IsPotential (G : Set (SymmetricProductSpace S d)) (f : SymmetricProductSpace S d → ℤ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus a) (torus b) x y) (n n' : ℤ),
    IsClassMultiplicity a b z φ n → IsClassMultiplicity a b z' φ n' → n = n' + f y - f x

variable {a b z z'}

/-- If the periodic domains that vanish at `z` vanish at `z'`, the loops are balanced. -/
theorem hasBalancedLoops_of_periodic (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hz : z ∈ offCurves a b) (hz' : z' ∈ offCurves a b)
    (h : ∀ P : S → ℤ, Manifold3.IsPeriodicDomain univ (curveUnion a) (curveUnion b) {z} P →
      P z' = 0) (x : SymmetricProductSpace S d) : HasBalancedLoops a b z z' x := by
  intro φ n n' hn hn'
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have e := h _ (hf.isPeriodicDomain_sub_const ha hb (B := {z}) (n := f z) (by simp))
  have e₁ : n = f z := (hf z hz n).1 hn
  have e₂ : n' = f z' := (hf z' hz' n').1 hn'
  have e₃ : f z' - f z = 0 := e
  omega

/-- **Potentials exist** on generators joined to one whose loops are balanced. -/
theorem exists_isPotential (hz : z ∈ offCurves a b) (hz' : z' ∈ offCurves a b)
    {G : Set (SymmetricProductSpace S d)} (hG : G ⊆ torus a ∩ torus b)
    {x₀ : SymmetricProductSpace S d} (hx₀ : x₀ ∈ torus a ∩ torus b)
    (hloop : HasBalancedLoops a b z z' x₀)
    (hjoin : ∀ x ∈ G, Nonempty (WhitneyClass (torus a) (torus b) x₀ x)) :
    ∃ f, IsPotential a b z z' G f := by
  classical
  have key : ∀ {p : S}, p ∈ offCurves a b → ∀ {x y : SymmetricProductSpace S d}
      (φ : WhitneyClass (torus a) (torus b) x y), ∃! n, IsClassMultiplicity a b p φ n :=
    fun hp _ _ φ => CLS.existsUnique_hasClassMultiplicity (notMem_of_mem_offCurves hp).1
      (notMem_of_mem_offCurves hp).2 φ
  choose m hm _ using fun x y (φ : WhitneyClass (torus a) (torus b) x y) => key hz φ
  choose m' hm' _ using fun x y (φ : WhitneyClass (torus a) (torus b) x y) => key hz' φ
  let f : SymmetricProductSpace S d → ℤ := fun x => if h : x ∈ G then
    m x₀ x (hjoin x h).some - m' x₀ x (hjoin x h).some else 0
  refine ⟨f, fun x hx y hy φ n n' hn hn' => ?_⟩
  set cx := (hjoin x hx).some
  set cy := (hjoin y hy).some
  set dy := (classEquiv (hG hy) hx₀).symm (classEquiv hx₀ (hG hy) cy).symm
  have hy₀ := isClassMultiplicity_juxtapose hz hx₀ (hG hy) hx₀ (hm _ _ cy) (hm _ _ dy)
  have hy₀' := isClassMultiplicity_juxtapose hz' hx₀ (hG hy) hx₀ (hm' _ _ cy) (hm' _ _ dy)
  have hφ := isClassMultiplicity_juxtapose hz hx₀ (hG hy) hx₀
    (isClassMultiplicity_juxtapose hz hx₀ (hG hx) (hG hy) (hm _ _ cx) hn) (hm _ _ dy)
  have hφ' := isClassMultiplicity_juxtapose hz' hx₀ (hG hy) hx₀
    (isClassMultiplicity_juxtapose hz' hx₀ (hG hx) (hG hy) (hm' _ _ cx) hn') (hm' _ _ dy)
  have e₁ := hloop _ _ _ hy₀ hy₀'
  have e₂ := hloop _ _ _ hφ hφ'
  have ex : f x = m _ _ cx - m' _ _ cx := dif_pos hx
  have ey : f y = m _ _ cy - m' _ _ cy := dif_pos hy
  omega

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
  TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y : SymmetricProductSpace S d}

/-- When the classes with discs are not negative at `z`, the count at every drop of levels is that
of the discs of that multiplicity. -/
theorem levelCount_eq_diskCount (hpos : ∀ φ : WhitneyClass (torus a) (torus b) x y,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty →
        ∀ n, IsClassMultiplicity a b z φ n → 0 ≤ n) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b z J x y n =
      diskCount SymmetricProductSpace.mk a b J x y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ k, IsClassMultiplicity a b z φ k ↔ k = n := by
  by_cases hn : n < 0
  · rw [levelCount, if_pos hn, diskCount]
    refine (finsum_eq_zero_of_forall_eq_zero fun φ => ?_).symm
    split_ifs with h
    · rcases Set.eq_empty_or_nonempty
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) with he | he
      · simp only [torus] at he
        simp [he]
      · exact absurd (hpos φ he n ((h.2.2 n).2 rfl)) (not_le.2 hn)
    · rfl
  · rw [levelCount, if_neg hn]
    rfl

/-- **The counts of discs at `z'` are those at `z` renumbered by the potential.** -/
theorem levelCount_eq_rebaseCoeff (hz : z ∈ offCurves a b) (hz' : z' ∈ offCurves a b)
    {G : Set (SymmetricProductSpace S d)} {f : SymmetricProductSpace S d → ℤ}
    (hf : IsPotential a b z z' G f) (hx : x ∈ G) (hy : y ∈ G)
    (hpos : ∀ φ : WhitneyClass (torus a) (torus b) x y,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty →
        ∀ n, (IsClassMultiplicity a b z φ n → 0 ≤ n) ∧ (IsClassMultiplicity a b z' φ n → 0 ≤ n))
    (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b z' J x y n =
      rebaseCoeff f f (levelCount SymmetricProductSpace.mk a b z J) x y n := by
  rw [rebaseCoeff, levelCount_eq_diskCount fun φ h k => (hpos φ h k).2,
    levelCount_eq_diskCount fun φ h k => (hpos φ h k).1]
  congr 1
  funext φ
  obtain ⟨m, hm, hmu⟩ := CLS.existsUnique_hasClassMultiplicity (notMem_of_mem_offCurves hz).1
    (notMem_of_mem_offCurves hz).2 φ
  obtain ⟨m', hm', hmu'⟩ := CLS.existsUnique_hasClassMultiplicity (notMem_of_mem_offCurves hz').1
    (notMem_of_mem_offCurves hz').2 φ
  have e := hf x hx y hy φ m m' hm hm'
  refine propext (and_congr_right fun _ => ⟨fun h k => ?_, fun h k => ?_⟩)
  · have := (h m').1 hm'
    exact ⟨fun hk => by have := hmu k hk; omega,
      fun hk => by rwa [show k = m by omega]⟩
  · have := (h m).1 hm
    exact ⟨fun hk => by have := hmu' k hk; omega,
      fun hk => by rwa [show k = m' by omega]⟩

end Discs

section Triangles

variable (a b c : Fin d → Set S) (z z' : S) {θ : SymmetricProductSpace S d}
  (Sel : ∀ x v, TriangleClass (torus a) (torus b) (torus c) x θ v → Prop)

/-- On the selected classes with first vertex in `G` and third in `H` the multiplicity at `z` less
that at `z'` is `g v - f x`. -/
def IsTrianglePotential (G H : Set (SymmetricProductSpace S d))
    (f g : SymmetricProductSpace S d → ℤ) : Prop :=
  ∀ x ∈ G, ∀ v ∈ H, ∀ ψ, Sel x v ψ → ∀ n n' : ℤ,
    IsTriangleMultiplicity z ψ n → IsTriangleMultiplicity z' ψ n' → n = n' + g v - f x

/-- At the two points the multiplicities of `ψ` are those of `ψ₀` with those of classes of discs
at the three vertices added. -/
def DifferByDiscs {x₀ v₀ x v : SymmetricProductSpace S d}
    (ψ₀ : TriangleClass (torus a) (torus b) (torus c) x₀ θ v₀)
    (ψ : TriangleClass (torus a) (torus b) (torus c) x θ v) : Prop :=
  ∃ (φ₁ : WhitneyClass (torus a) (torus b) x x₀) (φ₂ : WhitneyClass (torus b) (torus c) θ θ)
    (φ₃ : WhitneyClass (torus a) (torus c) v₀ v),
    ∀ p ∈ ({z, z'} : Set S), ∀ n₀ n₁ n₂ n₃ : ℤ, IsTriangleMultiplicity p ψ₀ n₀ →
      IsClassMultiplicity a b p φ₁ n₁ → IsClassMultiplicity b c p φ₂ n₂ →
      IsClassMultiplicity a c p φ₃ n₃ → IsTriangleMultiplicity p ψ (n₁ + (n₂ + n₀) + n₃)

/-- The number modulo two of the holomorphic triangles in the selected classes of index zero and
multiplicity `n` at `z`. -/
def selectedLevelCount (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x v : SymmetricProductSpace S d) (n : ℤ) : ZMod 2 :=
  ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x θ v, Sel x v ψ ∧
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard

/-- Selecting all classes gives the counts of the flavours. -/
theorem selectedLevelCount_univ (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x v : SymmetricProductSpace S d) (n : ℤ) :
    selectedLevelCount a b c z (θ := θ) (fun _ _ _ => True) J x v n =
      triangleLevelCount a b c z J x θ v n := by
  simp only [selectedLevelCount, triangleLevelCount, true_and]

variable {a b c z z' Sel}

/-- A class of triangles and a splice of it differ by discs. -/
theorem differByDiscs_splice (hza : ∀ k, z ∉ a k) (hzb : ∀ k, z ∉ b k) (hzc : ∀ k, z ∉ c k)
    (hza' : ∀ k, z' ∉ a k) (hzb' : ∀ k, z' ∉ b k) (hzc' : ∀ k, z' ∉ c k)
    {x₀ v₀ x v : SymmetricProductSpace S d}
    (ψ₀ : TriangleClass (torus a) (torus b) (torus c) x₀ θ v₀)
    (φ₁ : WhitneyClass (torus a) (torus b) x x₀) (φ₂ : WhitneyClass (torus b) (torus c) θ θ)
    (φ₃ : WhitneyClass (torus a) (torus c) v₀ v) :
    DifferByDiscs a b c z z' ψ₀ (spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ₀)) φ₃) := by
  refine ⟨φ₁, φ₂, φ₃, fun p hp n₀ n₁ n₂ n₃ h₀ h₁ h₂ h₃ => ?_⟩
  rcases hp with rfl | rfl
  · exact isTriangleMultiplicity_spliceThird hza hzb hzc
      (isTriangleMultiplicity_spliceFirst hza hzb hzc h₁
        (isTriangleMultiplicity_spliceSecond hza hzb hzc h₂ h₀)) h₃
  · exact isTriangleMultiplicity_spliceThird hza' hzb' hzc'
      (isTriangleMultiplicity_spliceFirst hza' hzb' hzc' h₁
        (isTriangleMultiplicity_spliceSecond hza' hzb' hzc' h₂ h₀)) h₃

/-- **Potentials exist on one class of triangles**: when any two selected classes differ by
discs, as by splicing or by doubly periodic domains, and the loops at `θ` are balanced, a
potential of the third pair moved by a constant serves. -/
theorem exists_isTrianglePotential (hza : ∀ k, z ∉ a k) (hzb : ∀ k, z ∉ b k) (hzc : ∀ k, z ∉ c k)
    (hza' : ∀ k, z' ∉ a k) (hzb' : ∀ k, z' ∉ b k) (hzc' : ∀ k, z' ∉ c k)
    {G H : Set (SymmetricProductSpace S d)} {f g : SymmetricProductSpace S d → ℤ}
    (hf : IsPotential a b z z' G f) (hg : IsPotential a c z z' H g)
    (hθ : HasBalancedLoops b c z z' θ)
    (hrel : ∀ x₀ ∈ G, ∀ v₀ ∈ H, ∀ x ∈ G, ∀ v ∈ H, ∀ ψ₀ ψ, Sel x₀ v₀ ψ₀ → Sel x v ψ →
      DifferByDiscs a b c z z' ψ₀ ψ) :
    ∃ g', IsPotential a c z z' H g' ∧ IsTrianglePotential a b c z z' Sel G H f g' := by
  classical
  by_cases hS : ∃ x₀ ∈ G, ∃ v₀ ∈ H, ∃ ψ₀, Sel x₀ v₀ ψ₀
  · obtain ⟨x₀, hx₀, v₀, hv₀, ψ₀, h₀⟩ := hS
    obtain ⟨n₀, hn₀, -⟩ := existsUnique_isTriangleMultiplicity hza hzb hzc ψ₀
    obtain ⟨n₀', hn₀', -⟩ := existsUnique_isTriangleMultiplicity hza' hzb' hzc' ψ₀
    refine ⟨fun v => g v + (n₀ - n₀' + f x₀ - g v₀), fun x hx y hy φ n n' hn hn' => ?_,
      fun x hx v hv ψ hψ n n' hn hn' => ?_⟩
    · have := hg x hx y hy φ n n' hn hn'
      dsimp only
      omega
    obtain ⟨φ₁, φ₂, φ₃, hsum⟩ := hrel x₀ hx₀ v₀ hv₀ x hx v hv ψ₀ ψ h₀ hψ
    obtain ⟨p₁, hp₁⟩ := CLS.exists_hasClassMultiplicity hza hzb φ₁
    obtain ⟨q₁, hq₁⟩ := CLS.exists_hasClassMultiplicity hza' hzb' φ₁
    obtain ⟨p₂, hp₂⟩ := CLS.exists_hasClassMultiplicity hzb hzc φ₂
    obtain ⟨q₂, hq₂⟩ := CLS.exists_hasClassMultiplicity hzb' hzc' φ₂
    obtain ⟨p₃, hp₃⟩ := CLS.exists_hasClassMultiplicity hza hzc φ₃
    obtain ⟨q₃, hq₃⟩ := CLS.exists_hasClassMultiplicity hza' hzc' φ₃
    have e₁ := hf x hx x₀ hx₀ φ₁ p₁ q₁ hp₁ hq₁
    have e₂ := hθ φ₂ p₂ q₂ hp₂ hq₂
    have e₃ := hg v₀ hv₀ v hv φ₃ p₃ q₃ hp₃ hq₃
    have e := (existsUnique_isTriangleMultiplicity hza hzb hzc ψ).unique hn
      (hsum z (mem_insert _ _) _ _ _ _ hn₀ hp₁ hp₂ hp₃)
    have e' := (existsUnique_isTriangleMultiplicity hza' hzb' hzc' ψ).unique hn'
      (hsum z' (mem_insert_of_mem _ rfl) _ _ _ _ hn₀' hq₁ hq₂ hq₃)
    dsimp only
    omega
  · exact ⟨g, hg, fun x hx v hv ψ hψ => absurd ⟨x, hx, v, hv, ψ, hψ⟩ hS⟩

/-- **The counts of selected triangles at `z'` are those at `z` renumbered by the potentials.** -/
theorem selectedLevelCount_eq_rebaseCoeff (hza : ∀ k, z ∉ a k) (hzb : ∀ k, z ∉ b k)
    (hzc : ∀ k, z ∉ c k) (hza' : ∀ k, z' ∉ a k) (hzb' : ∀ k, z' ∉ b k) (hzc' : ∀ k, z' ∉ c k)
    {G H : Set (SymmetricProductSpace S d)} {f g : SymmetricProductSpace S d → ℤ}
    (hfg : IsTrianglePotential a b c z z' Sel G H f g)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {x v : SymmetricProductSpace S d} (hx : x ∈ G) (hv : v ∈ H) (n : ℤ) :
    selectedLevelCount a b c z' Sel J x v n =
      rebaseCoeff f g (selectedLevelCount a b c z Sel J) x v n := by
  rw [rebaseCoeff, selectedLevelCount, selectedLevelCount]
  congr 2
  ext u
  refine exists_congr fun ψ => and_congr_right fun hψ => and_congr_right fun _ =>
    and_congr_left fun _ => ?_
  obtain ⟨m, hm, hmu⟩ := existsUnique_isTriangleMultiplicity hza hzb hzc ψ
  obtain ⟨m', hm', hmu'⟩ := existsUnique_isTriangleMultiplicity hza' hzb' hzc' ψ
  have e := hfg x hx v hv ψ hψ m m' hm hm'
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have := (h m').1 hm'
    exact ⟨fun hk => by have := hmu k hk; omega, fun hk => by rwa [show k = m by omega]⟩
  · have := (h m).1 hm
    exact ⟨fun hk => by have := hmu' k hk; omega, fun hk => by rwa [show k = m' by omega]⟩

end Triangles

section Periodic

variable {a b c : Fin d → Circle → S} {z z' : S}

omit [RiemannSurface S] [Nonempty S] in
/-- **A periodic domain at a point across one circle.**  When, next to a point of the `i`-th
circle of the second family off all others, the left side is in the region of `z'` and the right
one in that of `z`, a triply periodic domain takes at `z'` its coefficient at this circle. -/
theorem eq_coefficient_of_separated {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {i : Fin d} {s : Circle}
    (hs : b i s ∉ otherCircles b (Manifold3.circleSet a ∪ Manifold3.circleSet c) i)
    (hside : ∃ᶠ r : ℝ in 𝓝[>] 0,
      (chartAt ℂ (b i s)).symm (chartAt ℂ (b i s) (b i s) + r * (Complex.I * velocity (b i) s)) ∈
          connectedComponentIn (offTriple a b c) z' ∧
        (chartAt ℂ (b i s)).symm
          (chartAt ℂ (b i s) (b i s) - r * (Complex.I * velocity (b i) s)) ∈
          connectedComponentIn (offTriple a b c) z) :
    P z' = jb i := by
  obtain ⟨r, ⟨hl, hr⟩, hj⟩ := (hside.and_eventually (hP.2.2.2.1 i s hs)).exists
  have hl' := connectedComponentIn_nonempty_iff.1 ⟨_, hl⟩
  have hr' := connectedComponentIn_nonempty_iff.1 ⟨_, hr⟩
  rwa [hP.1 z' hl' _ hl, hP.1 z hr' _ hr, hP.2.1, sub_zero] at hj

omit [RiemannSurface S] [Nonempty S] in
/-- Classes of triangles that differ by such a domain and a constant have differences of
multiplicities at the two points that differ by the coefficient. -/
theorem difference_add_coefficient {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {i : Fin d} (hz' : P z' = jb i) {f f' : S → ℤ}
    {t : ℤ} (hz₁ : f' z = f z + P z + t) (hz₂ : f' z' = f z' + P z' + t) :
    f' z - f' z' = f z - f z' - jb i := by
  rw [hz₁, hz₂, hz', hP.2.1]
  ring

end Periodic

end FloerAnalysis.BasepointChange
