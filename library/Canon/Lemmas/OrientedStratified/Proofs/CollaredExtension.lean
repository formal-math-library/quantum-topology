/-
Smooth strata with given collars.
-/
import Canon.Lemmas.OrientedStratified.Collar
import Canon.Lemmas.OrientedStratified.Proofs.SmoothExtension

/-!
# Smooth strata with given collars

Let the interior of a manifold with boundary have strata that are oriented topological manifolds of
dimension at most three, and let the boundary have collars with smooth strata.  Then the manifold
has smooth strata that extend those of the collars.

## Main results

* `OrientedStratified.Stratification.exists_of_pieces`: two compatible open pieces.
* `OrientedStratified.Stratification.exists_of_collar`
-/

open Set Filter Topology SignedModel

universe u

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {Z U V E : Type u} [TopologicalSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E]

/-- Two open pieces that cover a space and whose change is an isomorphism make the space a
stratified manifold. -/
theorem exists_of_pieces (S : Stratification C n U) (T : Stratification C n E) {i : U → Z}
    {f : E → Z} (hi : IsOpenEmbedding i) (hf : IsOpenEmbedding f)
    (hcov : ∀ z, z ∈ range i ∨ z ∈ range f)
    (h : ∀ p, f p ∈ range i → ∃ φ, T.IsOrientedIsoAt S φ p ∧ i ∘ φ =ᶠ[𝓝 p] f) :
    ∃ R : Stratification C n Z, (∀ u, S.IsOrientedIsoAt R i u) ∧ ∀ p, T.IsOrientedIsoAt R f p := by
  let A : ∀ b, Stratification C n (twoSpaces U E b) := fun
    | false => S
    | true => T
  let g : ∀ b, twoSpaces U E b → Z := fun
    | false => i
    | true => f
  have hg : ∀ b, IsOpenEmbedding (g b) := fun
    | false => hi
    | true => hf
  have hgc : ∀ z, ∃ b, z ∈ range (g b) := fun z => (hcov z).elim (⟨false, ·⟩) (⟨true, ·⟩)
  have h' : ∀ u, i u ∈ range f → ∃ φ, S.IsOrientedIsoAt T φ u ∧ f ∘ φ =ᶠ[𝓝 u] i := by
    rintro u ⟨p, hp⟩
    obtain ⟨φ, hφ, heq⟩ := h p ⟨u, hp.symm⟩
    obtain ⟨ψ, hψ, hψp, hright, -⟩ := hφ.exists_inverse
    obtain rfl : φ p = u := hi.injective (heq.self_of_nhds.trans hp)
    have ht : Tendsto ψ (𝓝 (φ p)) (𝓝 p) := by simpa only [ContinuousAt, hψp] using hψ.1.continuousAt
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hright, ht.eventually heq] with w hw hw'
    exact hw'.symm.trans (congrArg i hw)
  have hcomp : ∀ b c y, g b y ∈ range (g c) →
      ∃ φ, (A b).IsOrientedIsoAt (A c) φ y ∧ g c ∘ φ =ᶠ[𝓝 y] g b := by
    rintro (_ | _) (_ | _) y hy
    exacts [⟨id, isOrientedIsoAt_id _ y, .rfl⟩, h' y hy, h y hy, ⟨id, isOrientedIsoAt_id _ y, .rfl⟩]
  exact ⟨glue A g hg hgc hcomp S.isModel,
    isOrientedIsoAt_glue A g hg hgc hcomp S.isModel false,
    isOrientedIsoAt_glue A g hg hgc hcomp S.isModel true⟩

/-- **Smooth strata with given collars.**  Let `U` be an open part of a space, with strata that are
oriented topological manifolds of dimension at most three, and let the other points lie in an open
collar `E`, a manifold with boundary that has smooth oriented strata.  If the strata and their
orientations agree on the interior `V` of the collar, then the whole space has smooth strata that
are those of the collar there and have the given orientations. -/
theorem exists_of_collar [T2Space U] [SecondCountableTopology U] (hn : n ≤ 3) {F : ℕ → Set U}
    (hF : Monotone F) (hFn : F n = univ) (a : MaximalAtlas (degreeGroupoid (fullSpace n)) U)
    (o : ∀ j, MaximalAtlas (degreeGroupoid (fullSpace j)) (stratumOf F j))
    (T₀ : Stratification fullSpace n V) (T : Stratification halfSpace n E) {k : V → E}
    (hk : Function.Injective k) (hkT : ∀ v, T₀.toHalf.IsOrientedIsoAt T k v) {i : U → Z}
    (hi : IsOpenEmbedding i) {f : E → Z} (hf : IsOpenEmbedding f)
    (hcov : ∀ z, z ∈ range i ∨ z ∈ range f) (hfi : ∀ p, f p ∈ range i → p ∈ range k) {g : V → U}
    (hg : ∀ v, i (g v) = f (k v)) (hgF : ∀ j v, g v ∈ F j ↔ v ∈ T₀.skeleton j)
    (hga : ∀ v, T₀.orientation.IsIsoAt a g v)
    (hgs : ∀ {j v}, v ∈ T₀.stratum j → g v ∈ stratumOf F j)
    (hgo : ∀ j v, (T₀.strataAtlas j).topological.IsIsoAt (o j) (fun v => ⟨g v, hgs v.2⟩) v) :
    ∃ (s : ∀ j, MaximalAtlas (smoothGroupoid (fullSpace j)) (stratumOf F j))
      (S : Stratification fullSpace n U) (R : Stratification halfSpace n Z),
      S = ⟨F, hF, hFn, a, s, .inl rfl⟩ ∧ (∀ j, (s j).topological = o j) ∧
        (∀ u, S.toHalf.IsOrientedIsoAt R i u) ∧ ∀ p, T.IsOrientedIsoAt R f p := by
  have hko : IsOpenEmbedding k := isOpenEmbedding_of_isOrientedIsoAt hk hkT
  have hgo' : IsOpenEmbedding g := .of_comp g hi (by
    rw [show i ∘ g = f ∘ k from funext hg]
    exact hf.comp hko)
  obtain ⟨s, hs, hso⟩ := exists_strataAtlas hn hF hFn a o T₀ hgo' hgF hga hgs hgo
  obtain ⟨R, hRi, hRf⟩ := exists_of_pieces (toHalf ⟨F, hF, hFn, a, s, .inl rfl⟩) T hi hf hcov
    fun p hp => by
      obtain ⟨v, rfl⟩ := hfi p hp
      obtain ⟨ψ, hψ, hψv, hright, -⟩ := (hkT v).exists_inverse
      refine ⟨g ∘ ψ, hψ.comp ((hψv.symm ▸ hso v).toHalf), ?_⟩
      filter_upwards [hright] with w hw
      exact (hg _).trans (congrArg f hw)
  exact ⟨s, _, R, rfl, hs, hRi, hRf⟩

end OrientedStratified.Stratification
