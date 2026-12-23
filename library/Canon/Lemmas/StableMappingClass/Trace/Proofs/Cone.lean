import Canon.Lemmas.StableMappingClass.Trace.Proofs.Slide

/-!
# Traces along cones

The cone path with weight `w` runs between the constant map at a vertex (`w = 0`) and a simplicial
map `f` (`w = 1`).  Its traces are natural in the simplex, compose by splicing the weights, and are
straight cylinders for the weight one.  Weights that do not depend on the parameter give the
traces that shrink a family of objects to its member at a vertex and back.

## Main definitions

* `StableMappingClass.Trace.conePath`, `StableMappingClass.Trace.coneBordism`.

## Main results

* `StableMappingClass.Trace.coneBordism_pullback`, `StableMappingClass.Trace.coneBordism_comp`,
  `StableMappingClass.Trace.coneBordism_one`.
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {l m k : ℕ}

/-- The path between the constant map at `v` and the map `f` with weight `w`. -/
def conePath (v : Fin (l + 1)) (f : Fin (m + 1) → Fin (l + 1)) (w : ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (u : ℝ) (e : Fin (m + 1) → ℝ) : Fin (l + 1) → ℝ :=
  (1 - w u e) • ExtSimplex.pushforward (fun _ : Fin (m + 1) => v) e +
    w u e • ExtSimplex.pushforward f e

variable {v : Fin (l + 1)} {f : Fin (m + 1) → Fin (l + 1)} {w : ℝ → (Fin (m + 1) → ℝ) → ℝ}

/-- A smooth weight gives a path. -/
theorem isPath_conePath (v : Fin (l + 1)) (f : Fin (m + 1) → Fin (l + 1))
    (hw : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w p.1 p.2) :
    IsPath (conePath v f w) := by
  refine ⟨((contDiff_const.sub hw).smul ((ExtSimplex.pushforward _).contDiff.comp contDiff_snd)).add
    (hw.smul ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)), fun u e => ?_⟩
  have hsum : ∀ g : Fin (m + 1) → Fin (l + 1),
      ∑ j, ExtSimplex.pushforward g e j = ∑ i, e i := fun g => by
    simp only [ExtSimplex.pushforward_apply]
    exact Finset.sum_fiberwise _ g _
  simp only [conePath, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum]
  ring

/-- The weight one gives the map. -/
theorem conePath_of_one {u : ℝ} {e : Fin (m + 1) → ℝ} (h : w u e = 1) :
    conePath v f w u e = ExtSimplex.pushforward f e := by
  simp [conePath, h]

/-- The weight zero gives the vertex. -/
theorem conePath_of_zero {u : ℝ} {e : Fin (m + 1) → ℝ} (h : w u e = 0) :
    conePath v f w u e = ExtSimplex.pushforward (fun _ : Fin (m + 1) => v) e := by
  simp [conePath, h]

/-- A weight one below a little after `a` pins the path to the map. -/
theorem isPinnedBelow_conePath_one {a : ExtSimplex m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (s : ExtSimplex m) u, u < a s + δ → w u s.1 = 1) :
    IsPinnedBelow (conePath v f w) f a :=
  ⟨fun _ => δ, continuous_const, fun _ => hδ, fun s u hu => conePath_of_one (h s u hu)⟩

/-- A weight zero below a little after `a` pins the path to the vertex. -/
theorem isPinnedBelow_conePath_zero {a : ExtSimplex m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (s : ExtSimplex m) u, u < a s + δ → w u s.1 = 0) :
    IsPinnedBelow (conePath v f w) (fun _ => v) a :=
  ⟨fun _ => δ, continuous_const, fun _ => hδ, fun s u hu => conePath_of_zero (h s u hu)⟩

/-- A weight one from a little before `b` on pins the path to the map. -/
theorem isPinnedAbove_conePath_one {b : ExtSimplex m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (s : ExtSimplex m) u, b s - δ < u → w u s.1 = 1) :
    IsPinnedAbove (conePath v f w) f b :=
  ⟨fun _ => δ, continuous_const, fun _ => hδ, fun s u hu => conePath_of_one (h s u hu)⟩

/-- A weight zero from a little before `b` on pins the path to the vertex. -/
theorem isPinnedAbove_conePath_zero {b : ExtSimplex m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (s : ExtSimplex m) u, b s - δ < u → w u s.1 = 0) :
    IsPinnedAbove (conePath v f w) (fun _ => v) b :=
  ⟨fun _ => δ, continuous_const, fun _ => hδ, fun s u hu => conePath_of_zero (h s u hu)⟩

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-- A retiming with the times and manifolds of a family is that family. -/
theorem retime_eq {A B : CobObj F E d l} (hcyl : A.cylinder = B.cylinder) :
    retime A B.isSmooth_time = B :=
  CobObj.ext rfl hcyl

/-- The trace along a cone, between given objects with the pinned manifolds. -/
def coneBordism (A : CobObj F E d l) (v : Fin (l + 1)) (f : Fin (m + 1) → Fin (l + 1))
    {w : ℝ → (Fin (m + 1) → ℝ) → ℝ} (hw : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w p.1 p.2)
    {A₀ A₁ : CobObj F E d m} {f₀ f₁ : Fin (m + 1) → Fin (l + 1)}
    (e₀ : (A.pullback f₀).cylinder = A₀.cylinder) (e₁ : (A.pullback f₁).cylinder = A₁.cylinder)
    (hlt : ∀ s, A₀.time s < A₁.time s) (h₀ : IsPinnedBelow (conePath v f w) f₀ A₀.time)
    (h₁ : IsPinnedAbove (conePath v f w) f₁ A₁.time) : Bordism A₀ A₁ where
  graph := traceGraph (isPath_conePath v f hw) A ∩
    {z | A₀.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ A₁.time (graphParam z)}
  time_lt := hlt
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := retime_eq e₀ ▸
    (traceBordism (isPath_conePath v f hw) A A₀.isSmooth_time A₁.isSmooth_time hlt h₀
        h₁).collar_left
  collar_right := retime_eq e₁ ▸
    (traceBordism (isPath_conePath v f hw) A A₀.isSmooth_time A₁.isSmooth_time hlt h₀
      h₁).collar_right
  isFamily :=
    (traceBordism (isPath_conePath v f hw) A A₀.isSmooth_time A₁.isSmooth_time hlt h₀ h₁).isFamily

section

variable {A : CobObj F E d l} {hw : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w p.1 p.2}
  {A₀ A₁ : CobObj F E d m} {f₀ f₁ : Fin (m + 1) → Fin (l + 1)}
  (e₀ : (A.pullback f₀).cylinder = A₀.cylinder) (e₁ : (A.pullback f₁).cylinder = A₁.cylinder)
  (hlt : ∀ s, A₀.time s < A₁.time s) (h₀ : IsPinnedBelow (conePath v f w) f₀ A₀.time)
  (h₁ : IsPinnedAbove (conePath v f w) f₁ A₁.time)

/-- Traces along cones have positive boundary. -/
theorem isPositiveBordism_coneBordism :
    PositiveBoundary.IsPositiveBordism (coneBordism A v f hw e₀ e₁ hlt h₀ h₁) :=
  isPositiveBordism_trace (isPath_conePath v f hw) A A₀.isSmooth_time A₁.isSmooth_time hlt h₀ h₁

/-- Traces along cones are natural in the simplex. -/
theorem coneBordism_pullback (g : Fin (k + 1) → Fin (m + 1))
    {w' : ℝ → (Fin (k + 1) → ℝ) → ℝ}
    {hw' : ContDiff ℝ ∞ fun p : ℝ × (Fin (k + 1) → ℝ) => w' p.1 p.2}
    (hww : ∀ u (s : ExtSimplex k), w u (ExtSimplex.map g s).1 = w' u s.1)
    {g₀ g₁ : Fin (k + 1) → Fin (l + 1)}
    (e₀' : (A.pullback g₀).cylinder = (A₀.pullback g).cylinder)
    (e₁' : (A.pullback g₁).cylinder = (A₁.pullback g).cylinder)
    (h₀' : IsPinnedBelow (conePath v (f ∘ g) w') g₀ (A₀.pullback g).time)
    (h₁' : IsPinnedAbove (conePath v (f ∘ g) w') g₁ (A₁.pullback g).time) :
    (coneBordism A v f hw e₀ e₁ hlt h₀ h₁).pullback g =
      coneBordism A v (f ∘ g) hw' e₀' e₁' (fun _ => hlt _) h₀' h₁' := by
  refine Bordism.ext (Set.ext fun z => and_congr ?_ Iff.rfl)
  have hpath : ∀ u, conePath v f w u (ExtSimplex.map g (graphParam z)).1 =
      conePath v (f ∘ g) w' u (graphParam z).1 := by
    intro u
    have hcomp : ∀ h : Fin (m + 1) → Fin (l + 1),
        ExtSimplex.pushforward h (ExtSimplex.map g (graphParam z)).1 =
          ExtSimplex.pushforward (h ∘ g) (graphParam z).1 := fun h =>
      congrArg Subtype.val (ExtSimplex.map_comp g h (graphParam z)).symm
    simp only [conePath, hww, hcomp]
    rfl
  exact mem_traceGraph_congr (isPath_conePath v f hw) (isPath_conePath v (f ∘ g) hw') A
    (z := GraphInf.map g z) (z' := z) rfl rfl rfl rfl (hpath _)
    (congrArg (fun h => deriv h _) (funext hpath))

/-- Spliced weights give composites. -/
theorem coneBordism_comp {A₂ : CobObj F E d m} {f₂ : Fin (m + 1) → Fin (l + 1)}
    (e₂ : (A.pullback f₂).cylinder = A₂.cylinder) (hlt' : ∀ s, A₁.time s < A₂.time s)
    {w₂ w₃ : ℝ → (Fin (m + 1) → ℝ) → ℝ}
    {hw₂ : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w₂ p.1 p.2}
    {hw₃ : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w₃ p.1 p.2}
    (k₁ : IsPinnedBelow (conePath v f w₂) f₁ A₁.time)
    (k₂ : IsPinnedAbove (conePath v f w₂) f₂ A₂.time)
    (n₀ : IsPinnedBelow (conePath v f w₃) f₀ A₀.time)
    (n₂ : IsPinnedAbove (conePath v f w₃) f₂ A₂.time)
    (hlow : ∀ (s : ExtSimplex m) u, u ≤ A₁.time s → ∀ᶠ u' in 𝓝 u, w₃ u' s.1 = w u' s.1)
    (hhigh : ∀ (s : ExtSimplex m) u, A₁.time s ≤ u → ∀ᶠ u' in 𝓝 u, w₃ u' s.1 = w₂ u' s.1) :
    (coneBordism A v f hw e₀ e₁ hlt h₀ h₁).comp (coneBordism A v f hw₂ e₁ e₂ hlt' k₁ k₂) =
      coneBordism A v f hw₃ e₀ e₂ (fun s => (hlt s).trans (hlt' s)) n₀ n₂ := by
  refine Bordism.ext (Set.ext fun z => ?_)
  set s := graphParam z
  have key : ∀ {w' : ℝ → (Fin (m + 1) → ℝ) → ℝ}
      (hw' : ContDiff ℝ ∞ fun p : ℝ × (Fin (m + 1) → ℝ) => w' p.1 p.2),
      (∀ᶠ u' in 𝓝 (graphTime z), w₃ u' s.1 = w' u' s.1) →
      (z ∈ traceGraph (isPath_conePath v f hw₃) A ↔
          z ∈ traceGraph (isPath_conePath v f hw') A) := by
    intro w' hw' h
    have hp : ∀ᶠ u' in 𝓝 (graphTime z), conePath v f w₃ u' s.1 = conePath v f w' u' s.1 :=
      h.mono fun u' hu => by simp only [conePath, hu]
    exact mem_traceGraph_congr (isPath_conePath v f hw₃) (isPath_conePath v f hw') A
      (z := z) (z' := z) rfl rfl rfl rfl hp.self_of_nhds (Filter.EventuallyEq.deriv_eq hp)
  constructor
  · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
    · exact ⟨(key hw (hlow s _ h2)).2 hz, h1, h2.trans (hlt' s).le⟩
    · exact ⟨(key hw₂ (hhigh s _ h1)).2 hz, (hlt s).le.trans h1, h2⟩
  · rintro ⟨hz, h1, h2⟩
    rcases le_total (graphTime z) (A₁.time s) with h | h
    · exact Or.inl ⟨(key hw (hlow s _ h)).1 hz, h1, h⟩
    · exact Or.inr ⟨(key hw₂ (hhigh s _ h)).1 hz, h, h2⟩

/-- The weight one gives the straight cylinder. -/
theorem coneBordism_one (hone : ∀ u (s : ExtSimplex m), w u s.1 = 1) :
    (coneBordism A v f hw e₀ e₁ hlt h₀ h₁).graph = (A.pullback f).cylinder ∩
      {z | A₀.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ A₁.time (graphParam z)} := by
  ext z
  exact and_congr_left' (mem_traceGraph_iff_pullback (isPath_conePath v f hw) A f
    (Filter.Eventually.of_forall fun u => conePath_of_one (hone u _)))

end

end StableMappingClass.Trace
