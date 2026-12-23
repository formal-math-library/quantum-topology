/-
Unknowns and equations given by functions near several closed orbits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.SwitchedSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.NearFunctions

/-!
# Functions near several closed orbits

Functions on the cylinders over closed orbits give unknowns and equations on the product and on the
ends of the surfaces of a current. Far out both are close.

## Main results

* `SeibergWitten.VortexSurface.OrbitEnds.eventually_isNear_tubeBorders`
-/

universe u

open EmbeddedContact FarFloer.Taubes Filter Manifold3 Set SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

private theorem range_append {m n : ℕ} {D : Type*} (f : Fin m → D) (g : Fin n → D) :
    range (Fin.append f g) = range f ∪ range g := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    refine i.addCases (fun i => ?_) fun i => ?_
    · exact .inl ⟨i, (Fin.append_left f g i).symm⟩
    · exact .inr ⟨i, (Fin.append_right f g i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, Fin.append_left f g i⟩
    · exact ⟨_, Fin.append_right f g i⟩

private theorem comp_append {m n : ℕ} {D D' : Type*} (F : D → D') (f : Fin m → D) (g : Fin n → D) :
    (fun i => F (Fin.append f g i)) = Fin.append (fun i => F (f i)) fun i => F (g i) :=
  funext (Fin.addCases (fun i => by rw [Fin.append_left, Fin.append_left]) fun i => by
    rw [Fin.append_right, Fin.append_right])

namespace FunctionBorder

variable {Y : Type*} (b c d : FunctionBorder Y)

theorem append_assoc : (b.append c).append d = b.append (c.append d) := by
  have h1 {m m' n n' : ℕ} {f : Fin m → ℝ → Y → ℍ[ℝ]} {f' : Fin m' → ℝ → Y → ℍ[ℝ]}
      {g : Fin n → ℝ → Y → ℍ[ℝ]} {g' : Fin n' → ℝ → Y → ℍ[ℝ]} (hm : m = m') (hn : n = n')
      (hf : f = f' ∘ Fin.cast hm) (hg : g = g' ∘ Fin.cast hn) :
      FunctionBorder.mk m n f g = ⟨m', n', f', g'⟩ := by
    subst hm hn
    rw [hf, hg]
    rfl
  exact h1 (Nat.add_assoc ..) (Nat.add_assoc ..) (Fin.append_assoc ..) (Fin.append_assoc ..)

theorem append_of_eq_zero {f g : Fin 0 → ℝ → Y → ℍ[ℝ]} : b.append ⟨0, 0, f, g⟩ = b :=
  congrArg₂ (FunctionBorder.mk _ _) (Fin.append_right_nil _ _ rfl) (Fin.append_right_nil _ _ rfl)

theorem range_append : range (b.append c).unknown ∪ range (b.append c).equation =
    range b.unknown ∪ range b.equation ∪ (range c.unknown ∪ range c.equation) := by
  rw [append, VortexSurface.range_append, VortexSurface.range_append]
  exact union_union_union_comm _ _ _ _

theorem move_append (a : ℝ) : (b.append c).move a = (b.move a).append (c.move a) :=
  congrArg₂ (FunctionBorder.mk _ _)
    (comp_append (fun (h : ℝ → Y → ℍ[ℝ]) t => h (t - a)) b.unknown c.unknown)
    (comp_append (fun (h : ℝ → Y → ℍ[ℝ]) t => h (t - a)) b.equation c.equation)

end FunctionBorder

section Support

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} (T : ι → LinearTube e)

private theorem tubeBorders_concat (f : ι → ValueBorder (ℝ × ℝ)) (l : List ι) (i : ι) :
    tubeBorders T f (l ++ [i]) = (tubeBorders T f l).append (tubeBorder (T i) (f i)) := by
  rw [tubeBorders, List.foldl_append]
  rfl

/-- The functions near the orbits are zero for small and for large times. -/
theorem eventually_tubeBorders_eq_zero {f : ι → ValueBorder (ℝ × ℝ)} {l : List ι}
    (hf : ∀ i ∈ l, (f i).IsTest) : ∀ᶠ R : ℝ in atTop,
      ∀ H ∈ range (tubeBorders T f l).unknown ∪ range (tubeBorders T f l).equation, ∀ t y,
        R ≤ |t| → H t y = 0 := by
  refine (eventually_all_finite ((finite_range _).union (finite_range _))).2 ?_
  induction l using List.reverseRecOn with
  | nil => rintro H (⟨i, -⟩ | ⟨i, -⟩) <;> exact i.elim0
  | append_singleton l i ih =>
    rw [tubeBorders_concat, FunctionBorder.range_append]
    rintro H (hH | hH)
    · exact ih (fun j hj => hf j (List.mem_append_left _ hj)) H hH
    · have h1 (n : ℕ) (g : ℝ × ℝ → ℂ) (hg : g ∈ range (f i).unknown ∪ range (f i).equation) :
          ∀ᶠ R : ℝ in atTop, ∀ t y, R ≤ |t| → tubeFunction (T i) (fun p => (((T i).period ^ n : ℝ) :
            ℂ)⁻¹ * g (p.1 / (T i).period, p.2 / (T i).period)) t y = 0 := by
        obtain ⟨-, -, R, hR⟩ := hf i (List.mem_append_right _ List.mem_cons_self) g hg
        filter_upwards [eventually_ge_atTop (R * (T i).period)] with R' hR' t y ht
        have h2 (x : ℝ) : g (t / (T i).period, x) = 0 := hR _ _ (by
          rw [abs_div, abs_of_pos (T i).period_pos, le_div_iff₀ (T i).period_pos]
          exact hR'.trans ht)
        simp only [tubeFunction, LinearTube.extend, h2, mul_zero]
        split_ifs
        · exact smul_eq_zero_of_right _ (by ext <;> simp)
        · rfl
      rcases hH with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact h1 1 _ (.inl ⟨j, rfl⟩)
      · exact h1 2 _ (.inr ⟨j, rfl⟩)

end Support

section Near

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {X : v.Domain → ℂ} {hX : IsSurfaceField v σ l X}

private theorem isNear_append {b b' c c' : ValueBorder v.Domain} {ε : ℝ} (h : b.IsNear hX ε b')
    (h' : c.IsNear hX ε c') : (b.append c).IsNear hX ε (b'.append c') := by
  obtain ⟨m, n, f, g⟩ := b
  obtain ⟨m', n', f', g'⟩ := b'
  obtain ⟨k, l, u, w⟩ := c
  obtain ⟨k', l', u', w'⟩ := c'
  obtain ⟨(rfl : m = m'), (rfl : n = n'), h1, h2⟩ := h
  obtain ⟨(rfl : k = k'), (rfl : l = l'), h3, h4⟩ := h'
  refine ⟨rfl, rfl, fun i => ?_, fun i => ?_⟩
  · refine i.addCases (fun i => ?_) fun i => ?_
    · simpa [ValueBorder.append] using h1 i
    · simpa [ValueBorder.append] using h3 i
  · refine i.addCases (fun i => ?_) fun i => ?_
    · simpa [ValueBorder.append] using h2 i
    · simpa [ValueBorder.append] using h4 i

end Near

section Graphs

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

theorem border_graphsSystem_append (δ : ℝ) (θ : ℝ → ℝ)
    (A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) (b c : FunctionBorder Y) :
    (graphsSystem G δ θ A (b.append c)).border =
      (graphsSystem G δ θ A b).border.append (graphsSystem G δ θ A c).border :=
  congrArg₂ (ValueBorder.mk _ _)
    (comp_append (fun h => onSum (.refl _) fun k => graphUnknown (G k) h) _ _)
    (comp_append (fun h => onSum (.refl _) fun k => graphEquation (G k) h) _ _)

end Graphs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  (hJ : IsCompatibleStructure α J) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} (N : OrbitEnds G T)

include hP hα hn hJ

/-- **Functions near several closed orbits** are near functions on the ends of the surfaces. -/
theorem OrbitEnds.eventually_isNear_tubeBorders {τ : ℤˣ} {f : ι → ValueBorder (ℝ × ℝ)}
    {ps : List (graphsCurve G).Domain} (hps : ∀ p ∈ ps, p ∈ (graphsCurve G).punctures ∧
      onSum (.refl _) (fun k => (G k).side) p = τ ∧ N.cover p = 1 ∧
      (∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
        onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p) ∧
      (f (N.orbit p)).IsTest) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (c : FunctionBorder Y) (A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ),
      (ps.foldl (fun b p => b.append ((N.border p f).carry (onSum (.refl _) fun k => (G k).side)
        (onSum (.refl _) fun k => (G k).turn) p ((s - (τ : ℤ) * N.height p) / N.period p)))
          (graphsSystem G 0 0 A c).border).IsNear (isSurfaceField_graphs G) ε
            (graphsSystem G 0 0 A (c.append
              ((tubeBorders T f (ps.map N.orbit)).move ((τ : ℤ) * s)))).border := by
  have h1 : ∀ᶠ s : ℝ in atTop, ∀ p ∈ ps, ∀ A,
      ((N.border p f).carry (onSum (.refl _) fun k => (G k).side)
        (onSum (.refl _) fun k => (G k).turn) p ((s - (τ : ℤ) * N.height p) / N.period p)).IsNear
          (isSurfaceField_graphs G) ε (graphsSystem G 0 0 A
            ((tubeBorder (T (N.orbit p)) (f (N.orbit p))).move ((τ : ℤ) * s))).border :=
    (eventually_all_finite ps.finite_toSet).2 fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hps p hp
      obtain ⟨s₀, hs₀⟩ := N.exists_isNear_tubeBorder hP hα hn hJ h1 h3 h4 h5 hε
      filter_upwards [eventually_ge_atTop s₀] with s hs A
      have h6 := hs₀ s hs A
      dsimp only at h6
      rwa [h2] at h6
  filter_upwards [h1] with s hs c A
  clear hps h1
  induction ps using List.reverseRecOn with
  | nil =>
    exact Eq.subst (motive := fun c' => (graphsSystem G 0 0 A c).border.IsNear
      (isSurfaceField_graphs G) ε (graphsSystem G 0 0 A c').border) c.append_of_eq_zero.symm
        (ValueBorder.isNear_self _ _ hε.le)
  | append_singleton ps p ih =>
    rw [List.foldl_append, List.map_append, List.map_singleton, tubeBorders_concat,
      FunctionBorder.move_append, ← FunctionBorder.append_assoc,
      border_graphsSystem_append]
    exact isNear_append (ih fun q hq => hs q (List.mem_append_left _ hq))
      (hs p (List.mem_append_right _ List.mem_cons_self) A)

end SeibergWitten.VortexSurface
