/-
Shadows of the cores of the two smoothings of a standard crossing, and the class of a framed
link with simple cores over the once-punctured torus.
-/
import Canon.Lemmas.Skein.CrossingModel
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.Punctured.Simple

/-!
# Shadows of the smoothings of a crossing; bands on simple cores

Let `p : M → F` be a map with fibre charts from an oriented three-manifold and let the core
system `c` be standard at a crossing in the fibre chart `φ` over the chart `e` of the base
(`Skein.Fibred.IsStandardCores`).  The cores of the two smoothings of the crossing are the points
of `c` outside the image of the standard ball together with the arcs of the smoothing
(`Skein.Fibred.IsStandardCores.exists_smoothings`).  This file reads these descriptions in the
base: the shadow of the cores of a smoothing is the shadow of `c` outside the square
`|x| ≤ 3`, `|y| ≤ 3` of the chart `e`, together with the two arcs of the smoothing in this
square; and over the square `|x| ≤ 4`, `|y| ≤ 4` the shadow of `c` is the cross of the two axes.

For the once-punctured torus the file also sharpens
`Skein.Punctured.exists_smul_pClass_of_isSimpleOver`: the system of lifted curves covers the
shadows of the cores of the given family of bands, and the class of the framed link and the
class of the system are multiples of each other.

## Main results

* `Skein.Fibred.IsStandardCores.shadow_inter_square`: over the square of a standard crossing the
  shadow of the cores is the cross of the two axes.
* `Skein.Fibred.IsStandardCores.shadow_of_arcs`: the shadow of a core system which is `c` outside
  the standard ball and given arcs of the plane `z = 0` inside.
* `Skein.Fibred.IsStandardCores.shadow_zeroArcs`, `Skein.Fibred.IsStandardCores.shadow_inftyArcs`:
  the shadows of the cores of the two smoothings of a standard crossing.
* `Skein.Punctured.exists_isPMulti_smul_pClass_of_isBandFamily`: the class of a framed link swept
  out by bands with regular cores without crossings, and the class of the system of lifted
  curves over the shadows of these cores, are multiples of each other.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- The shadow of the point of a fibre chart over the point `v` of the plane, at the height
`z`. -/
theorem IsFibreChart.proj_vec (h : IsFibreChart o p e φ) (v : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : p (φ !₂[v 0, v 1, z]) = e.symm v := by
  rw [h.proj]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- **The shadow of standard cores over the square of the crossing.**  Let the core system `c`
be standard at a crossing in a fibre chart over the chart `e` of the base.  Over the square
`|x| ≤ 4`, `|y| ≤ 4` of the chart `e` the shadow of the curves `c` is the cross of the two
axes. -/
theorem IsStandardCores.shadow_inter_square
    (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂) :
    {y | ∃ i s, p (c i s) = y} ∩ e.symm '' {v | |v 0| ≤ 4 ∧ |v 1| ≤ 4} =
      e.symm '' ({v | v 0 = 0 ∨ v 1 = 0} ∩ {v | |v 0| ≤ 4 ∧ |v 1| ≤ 4}) := by
  ext y
  constructor
  · rintro ⟨⟨i, s, rfl⟩, v, ⟨hv0, hv1⟩, hv⟩
    refine ⟨v, ⟨?_, hv0, hv1⟩, hv⟩
    have hq : p (c i s) = p (φ !₂[v 0, v 1, 0]) := by rw [hst.chart.proj_vec v 0, hv]
    rcases hst.column i s !₂[v 0, v 1, 0] hv0 hv1 hq with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · rintro ⟨v, ⟨h, hv0, hv1⟩, rfl⟩
    refine ⟨?_, v, ⟨hv0, hv1⟩, rfl⟩
    rcases h with h | h
    · refine ⟨i₂, t₂ + c₂ * v 1, ?_⟩
      rw [hst.strand_under (v 1) (abs_le.1 hv1), ← h]
      exact hst.chart.proj_vec v _
    · refine ⟨i₁, t₁ + c₁ * v 0, ?_⟩
      rw [hst.strand_over (v 0) (abs_le.1 hv0), ← h]
      exact hst.chart.proj_vec v _

/-- **The shadow after replacing the crossing by flat arcs.**  Let the core system `c` be
standard at a crossing in the fibre chart `φ` over the chart `e` of the base, and let the points
of the cores of the family of bands `b` be the points of `c` outside the image of the standard
ball, together with the image of the set of the plane `z = 0` cut out in the standard ball by
the condition `P x y`.  Then the shadow of the cores of `b` is the shadow of `c` outside the
square `|x| ≤ 3`, `|y| ≤ 3` of the chart `e`, together with the set cut out in this square by
`P`. -/
theorem IsStandardCores.shadow_of_arcs (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {m : ℕ} {b : Fin m → ℝ × ℝ → M} {P : ℝ → ℝ → Prop}
    (hcore : ∀ x, (∃ i s, b i (s, 0) = x) ↔
      ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨
        x ∈ φ '' ({q | q 2 = 0 ∧ P (q 0) (q 1)} ∩ standardBall)) :
    {y | ∃ i s, p (b i (s, 0)) = y} =
      ({y | ∃ i s, p (c i s) = y} \ e.symm '' {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) ∪
        e.symm '' ({v | P (v 0) (v 1)} ∩ {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) := by
  have hchart := hst.chart
  -- a point of the standard ball has its shadow in the square
  have hball : ∀ q ∈ standardBall, p (φ q) ∈ e.symm '' {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
    intro q hq
    refine ⟨!₂[q 0, q 1], ⟨hq 0, hq 1⟩, ?_⟩
    rw [hchart.proj]
  -- the two strands over the square lie in the standard ball
  have hstrand : ∀ i s, p (c i s) ∈ e.symm '' {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3} →
      c i s ∈ φ '' standardBall := by
    rintro i s ⟨v, ⟨hv0, hv1⟩, hv⟩
    have hq : p (c i s) = p (φ !₂[v 0, v 1, 0]) := by rw [hchart.proj_vec v 0, hv]
    have h4 : ∀ x : ℝ, |x| ≤ 3 → |x| ≤ 4 := fun x hx => hx.trans (by norm_num)
    rcases hst.column i s !₂[v 0, v 1, 0] (h4 _ hv0) (h4 _ hv1) hq with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · exact hv0
      · simp
      · exact (abs_hill_le_one _).trans (by norm_num)
    · refine ⟨_, fun k => ?_, h.symm⟩
      fin_cases k
      · simp
      · exact hv1
      · show |(-hill (v 1))| ≤ 3
        rw [abs_neg]
        exact (abs_hill_le_one _).trans (by norm_num)
  ext y
  constructor
  · rintro ⟨i, s, rfl⟩
    rcases (hcore (b i (s, 0))).1 ⟨i, s, rfl⟩ with ⟨⟨j, s', hj⟩, hout⟩ | ⟨q, ⟨⟨hq2, hP⟩, hq⟩, hqx⟩
    · refine Or.inl ⟨⟨j, s', by rw [hj]⟩, fun hmem => hout ?_⟩
      rw [← hj] at hmem ⊢
      exact hstrand j s' hmem
    · refine Or.inr ⟨!₂[q 0, q 1], ⟨hP, hq 0, hq 1⟩, ?_⟩
      rw [← hqx, hchart.proj]
  · rintro (⟨⟨j, s', rfl⟩, hout⟩ | ⟨v, ⟨hP, hv0, hv1⟩, rfl⟩)
    · obtain ⟨i, s, his⟩ := (hcore (c j s')).2
        (Or.inl ⟨⟨j, s', rfl⟩, fun ⟨q, hq, hqx⟩ => hout (hqx ▸ hball q hq)⟩)
      exact ⟨i, s, by rw [his]⟩
    · have hq : (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          {q | q 2 = 0 ∧ P (q 0) (q 1)} ∩ standardBall := by
        refine ⟨⟨rfl, hP⟩, fun k => ?_⟩
        fin_cases k
        · exact hv0
        · exact hv1
        · simp
      obtain ⟨i, s, his⟩ := (hcore (φ !₂[v 0, v 1, 0])).2 (Or.inr ⟨_, hq, rfl⟩)
      exact ⟨i, s, by rw [his, hchart.proj_vec v 0]⟩

/-- **The shadow of the cores of the `0`-smoothing.**  Let the core system `c` be standard at a
crossing in the fibre chart `φ` over the chart `e` of the base, and let the cores of the family
of bands `b₀` be those of the `0`-smoothing of the crossing, as given by
`Skein.Fibred.IsStandardCores.exists_smoothings`.  Then the shadow of the cores of `b₀` is the
shadow of `c` outside the square `|x| ≤ 3`, `|y| ≤ 3` of the chart `e`, together with the two
arcs `|y - x| = smoothAbs (x + y)` in this square. -/
theorem IsStandardCores.shadow_zeroArcs (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → M}
    (hcore : ∀ x, (∃ i s, b₀ i (s, 0) = x) ↔
      ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) :
    {y | ∃ i s, p (b₀ i (s, 0)) = y} =
      ({y | ∃ i s, p (c i s) = y} \ e.symm '' {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) ∪
        e.symm '' ({v | |v 1 - v 0| = smoothAbs (v 0 + v 1)} ∩ {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) :=
  hst.shadow_of_arcs (P := fun x y => |y - x| = smoothAbs (x + y)) hcore

/-- **The shadow of the cores of the `∞`-smoothing.**  Let the core system `c` be standard at a
crossing in the fibre chart `φ` over the chart `e` of the base, and let the cores of the family
of bands `b₁` be those of the `∞`-smoothing of the crossing, as given by
`Skein.Fibred.IsStandardCores.exists_smoothings`.  Then the shadow of the cores of `b₁` is the
shadow of `c` outside the square `|x| ≤ 3`, `|y| ≤ 3` of the chart `e`, together with the two
arcs `|x + y| = smoothAbs (y - x)` in this square. -/
theorem IsStandardCores.shadow_inftyArcs (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {n₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → M}
    (hcore : ∀ x, (∃ i s, b₁ i (s, 0) = x) ↔
      ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (inftyArcs ∩ standardBall)) :
    {y | ∃ i s, p (b₁ i (s, 0)) = y} =
      ({y | ∃ i s, p (c i s) = y} \ e.symm '' {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) ∪
        e.symm '' ({v | |v 0 + v 1| = smoothAbs (v 1 - v 0)} ∩ {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3}) :=
  hst.shadow_of_arcs (P := fun x y => |x + y| = smoothAbs (y - x)) hcore

end Skein.Fibred

namespace Skein.Punctured

open Skein.TorusProductToSum

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Bands on simple cores over the punctured torus.**  Let `b` be a family of bands of the
thickened once-punctured torus whose cores have regular shadows without crossings, and let `L`
be the framed link swept out by `b`.  Then there is a system of lifted curves `γ` of the plane
covering the shadows of the cores, `proj (γ i s) = (b i (s, 0)).1`, and the class of `L` in the
skein algebra and the class of the system `γ` are multiples of each other. -/
theorem exists_isPMulti_smul_pClass_of_isBandFamily {n : ℕ}
    {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b)
    (hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b i (s, 0)) univ)
    (h0 : Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b i (s, 0)) = ∅) :
    ∃ γ : Fin n → ℝ → ℝ × ℝ, IsPMulti γ ∧ (∀ i s, proj (γ i s) = (b i (s, 0)).1) ∧
      ∃ r s : R, SkeinModule.mk (thickenedOrientation o') R A L = r • pClass o' R A γ ∧
        pClass o' R A γ = s • SkeinModule.mk (thickenedOrientation o') R A L := by
  have hc := Fibred.isCoreSystem_of_isBandFamily hb
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have hE3 : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp
  -- the cores are pushed along the fibres to the level `0`
  obtain ⟨hc0, hspan⟩ := Fibred.coreSpan_eq_coreSpan_level (Fibred.isFibred_fst hE2 o') R A hc
    hreg h0
  -- the shadows of the cores are lifted to the plane
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => (b i (s, 0)).1 :=
    fun i => contMDiff_fst.comp (hc.1 i)
  have hσper : ∀ i s, (b i (s + 1, 0)).1 = (b i (s, 0)).1 :=
    fun i s => congrArg Prod.fst (hc.2.1 i s)
  choose γ w hγ hγl hγp hγw using fun i => exists_lift (hσ i) (hσper i)
  have hfun : (fun i s => ((b i (s, 0)).1, (0 : ℝ))) = fun i => liftCore (γ i) fun _ => 0 := by
    funext i s
    rw [liftCore, hγp i s]
  have hmulti : IsPMulti γ := by
    refine isPMulti_of_isCoreSystem_level hγ hγl hγw ?_
    rw [hfun] at hc0
    exact hc0
  refine ⟨γ, hmulti, hγp, ?_⟩
  -- the framed links with the cores of `b` span the line of the class of `γ`, and of `L`
  have hline : Fibred.coreSpan (thickenedOrientation o') R A (fun i s => b i (s, 0)) =
      Submodule.span R {pClass o' R A γ} := by
    rw [hspan, hfun, coreSpan_liftCore o' R A hmulti (fun _ => contDiff_const) fun _ _ => rfl]
  have hline' : Fibred.coreSpan (thickenedOrientation o') R A (fun i s => b i (s, 0)) =
      Submodule.span R {SkeinModule.mk (thickenedOrientation o') R A L} :=
    Fibred.coreSpan_eq_span_singleton (thickenedOrientation o') hE3 R A hb (fun _ _ => rfl) hL
  have h1 : SkeinModule.mk (thickenedOrientation o') R A L ∈
      Submodule.span R {pClass o' R A γ} := by
    rw [← hline]
    exact Fibred.mk_mem_coreSpan (thickenedOrientation o') R A hb hL
  have h2 : pClass o' R A γ ∈
      Submodule.span R {SkeinModule.mk (thickenedOrientation o') R A L} := by
    rw [← hline', hline]
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  exact ⟨r, s, hr.symm, hs.symm⟩

end Skein.Punctured
