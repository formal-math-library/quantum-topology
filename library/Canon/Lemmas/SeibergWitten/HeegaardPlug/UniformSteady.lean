/-
The uniform surface of a field that does not move is taken at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetRate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLocal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface

/-!
# Uniform surfaces at rest

If a field does not move, its rigid surface consists of lines that do not move. The unit field and
the section may still depend on the time. We replace them by their limits. The bounds of the surface
remain the same.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_uniform_steady`
-/

open FloerAnalysis HeegaardFloer
open Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {x : SymmetricProductSpace S g} {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {k : ℕ}

/-- **The rigid surface of a field that does not move** can be taken at rest. -/
theorem AlignedField.RigidSurface.exists_uniform_steady (hD : IsPlugDiagram a b c T)
    (hx : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x (.const _ x))
    (hxe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) (.const _ x) x x) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 1 < B) (hA : IsClosed A)
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1) (hk : k < T)
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) u G G x k k 0 δ₁
      η₁) (hG : R.field = fun _ => G) (hR : ∀ j s t, R.curve j (s, t) = R.curve j (0, t))
    (hrig : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
      (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) R.ends
      (N.surface (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test) :
    ∃ R' : N.RigidSurface K κ ℓ C η (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) u G G x k k 0 δ₁
        η₁, R'.field = R.field ∧ R'.curve = R.curve ∧ R'.zeros = R.zeros ∧ R'.static = R.static ∧
      (∀ t, R'.unit t = R'.unit 0 ∧ R'.length t = R'.length 0 ∧ R'.σ t = R'.σ 0) ∧
      R'.still.IsRigidSurface R'.cutoff R'.unit (fun _ : Unit => R'.tube) (fun _ => k)
        (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) R'.ends
        (N.surface (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) R'.curve) R'.σ R'.weight
          R'.test ∧
      ∀ {s : FineScale w d} {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}, R.IsUniform s e →
        R'.IsUniform s e := by
  have hT : 0 < T := by linarith [hD.lt]
  have hq : (fun ζ : ℂ => stripForm (.const (Metric.closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) =
      fun _ => x := funext fun _ => by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  obtain ⟨v, -, hv⟩ := R.hasSurface.isSteady_field.exists_tendsto (he := N.isFrame) 1
  obtain ⟨s, -, hs⟩ := R.hasSurface.isSteady.exists_tendsto (he := N.isFrame) 1
  obtain ⟨m, hfill, hS⟩ := R.isGuided.exists_hasSurface_end hD hκ hℓ hμ hd hε hB hA hFA hx hxe 1
    (.inl ⟨rfl, rfl⟩) (ξ' := R.curve)
    (fun j s t _ => tendsto_const_nhds.congr fun s' => (hR j s t).trans (hR j _ t).symm) hn hn1
    R.isFilled (G' := G) (fun y => by simp [hG]) R.hasSurface hv hs
  have hinv : R.still.IsInvertibleWith R.cutoff (fun _ => v) (fun _ : Unit => R.tube) (fun _ => k)
      (fun _ => k) (fun _ => k) (fun _ => s) R.weight R.test R.bound := by
    have h := R.isInvertibleWith_end 1 v s fun y => ⟨hv y, hs y⟩
    rwa [if_pos rfl, Subsingleton.elim ![] R.weight, Subsingleton.elim ![] R.test] at h
  have hZ := congrArg (fun q => N.surface q R.curve) hq
  beta_reduce at hZ
  let R' : N.RigidSurface K κ ℓ C η (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) u G G x k k 0 δ₁
      η₁ :=
    { R with
      unit := fun _ => v
      length := fun _ => m
      sheet := fun _ _ => 0
      σ := fun _ => s
      isFilled := fun t => hG ▸ hfill
      hasSurface := (congrArg (fun Z => R.still.HasSurface (fun _ => v) (fun _ => m)
        (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => k)
        (fun _ => F.short.rotation 0) R.ends Z (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => s)
          hZ).mpr hS
      exists_isNonresonant := ⟨0, F.isNonresonant hT hk ⟨∅, 0, rfl, fun _ _ _ _ => rfl, by simp⟩⟩
      isInvertibleWith := hinv
      isInvertibleWith_end := fun τ v' s' h => by
        obtain rfl : v = v' := funext fun y => tendsto_nhds_unique tendsto_const_nhds (h y).1
        obtain rfl : s = s' := funext fun y => tendsto_nhds_unique tendsto_const_nhds (h y).2
        rw [ite_self, Subsingleton.elim ![] R.weight, Subsingleton.elim ![] R.test]
        exact hinv }
  refine ⟨R', rfl, rfl, rfl, rfl, fun t => ⟨rfl, rfl, rfl⟩, ⟨{ hrig with
    isInvertible := hinv.isInvertible
    exists_end := fun τ => ⟨v, m, s, fun _ => k, {y | (0, y) ∈ N.surface (fun _ => x) R.curve},
      fun y => ⟨tendsto_const_nhds, tendsto_const_nhds⟩,
      fun y hy i t => hrig.ne_core (0, y) (hZ ▸ hy) i t, ?_, ?_⟩
    exists_isAxisChart := fun i => i.elim0 }, fun {s' e'} h => ?_⟩⟩
  · rw [← AlignedField.surface_eq_prod fun j s t _ => hR j s t]
    exact hS
  · rw [Subsingleton.elim ![] R.weight, Subsingleton.elim ![] R.test]
    exact hinv.isInvertible
  · have h1 := h.isInvertibleWith_end 1 v s fun y => ⟨hv y, hs y⟩
    rw [if_pos rfl] at h1
    exact { h with
      isInvertibleWith := by
        rwa [Subsingleton.elim ![] R.weight, Subsingleton.elim ![] R.test] at h1
      isInvertibleWith_end := fun τ v' s' h => by
        obtain rfl : v = v' := funext fun y => tendsto_nhds_unique tendsto_const_nhds (h y).1
        obtain rfl : s = s' := funext fun y => tendsto_nhds_unique tendsto_const_nhds (h y).2
        rwa [ite_self]
      eventually_eq := fun j p hp hp' => (h.eventually_eq j p hp hp').mono fun y hy =>
        ⟨hy.1, fun hy' _ => tendsto_nhds_unique (hs y) (tendsto_const_nhds.congr fun _ =>
          (hy.2.1 hy' _).symm), hy.2.2⟩ }

end SeibergWitten.HeegaardPlug
