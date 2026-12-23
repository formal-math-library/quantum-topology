/-
Open embeddings and open maps of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Pruned
import Canon.Lemmas.Topology.Conical.Refinement

/-!
# Open embeddings and open maps of stratified spaces

A conically smooth open embedding immerses the strata, since its inverse is differentiable along
them; so it is an open map of conically smooth stratified spaces.  The open embeddings are those
open maps which reflect the order of the strata and whose inverse is conically smooth.

## Main results

* `SharedLemmasB.immersesStrata`: an open embedding immerses the strata.
* `SharedLemmasB.isConicallySmoothOpenEmbedding_iff`: the open embeddings among the open maps.
-/

open Filter Set Topology

noncomputable section

namespace SharedLemmasB

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- A conically smooth open embedding immerses the strata. -/
theorem immersesStrata (hf : IsConicallySmoothOpenEmbedding f) : ImmersesStrata f := by
  intro φ hφ p₀
  obtain ⟨ψ, hψ, q₀, hq₀⟩ := Y.str.exists_locus_chart (f (φ.map (p₀, OpenCone.apex)))
  obtain ⟨h, D, hh, he, hD⟩ := hf.1.1.exists_hasFDerivAt hφ hψ hq₀.symm
  refine ⟨ψ, hψ, h, D, he, hD, ?_⟩
  subst hh
  obtain ⟨ho, -, -, hinv⟩ := hf.isOpenEmbeddingFamily (Fin 0 → ℝ)
  have : Nonempty X.carrier := ⟨φ.map (p₀, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hφe := X.str.isOpenEmbedding_map hφ
  have hfi := hf.1.2.1.injective
  set k : (Fin 0 → ℝ) × Y.carrier → X.carrier := fun z => Function.invFun f z.2 with hk
  have hkf : ∀ x (e : Fin 0 → ℝ), k (e, f x) = x := fun x _ =>
    Function.leftInverse_invFun hfi x
  set g := Function.invFun φ.map ∘ k ∘ ψ.prodMap (Fin 0 → ℝ) with hg
  have hs := hinv k (fun z => hkf _ _) ψ hψ φ hφ g fun z hz => Function.invFun_eq hz.2
  rw [ConicalLevel.SmoothOn.eq_1] at hs
  have hval : ∀ p, f (φ.map (p, OpenCone.apex)) = ψ.map (h p, OpenCone.apex) →
      g ((0, h p), OpenCone.apex) = (p, OpenCone.apex) := fun p hp => by
    refine (congrArg (Function.invFun φ.map) (?_ : k (0, ψ.map _) = φ.map (p, OpenCone.apex))).trans
      (Function.leftInverse_invFun hφe.injective _)
    exact (congrArg k (congrArg (Prod.mk 0) hp.symm)).trans (hkf _ _)
  have hU : IsOpen (ψ.prodMap (Fin 0 → ℝ) ⁻¹'
      ((range fun z : (Fin 0 → ℝ) × X.carrier => (z.1, f z.2)) ∩ k ⁻¹' range φ.map)) := by
    have hψc : Continuous (ψ.prodMap (Fin 0 → ℝ)) :=
      (continuous_fst.fst).prodMk ((Y.str.isOpenEmbedding_map hψ).continuous.comp
        ((continuous_fst.snd).prodMk continuous_snd))
    refine IsOpen.preimage hψc ?_
    convert ho.isOpenMap _ (hφe.isOpen_range.preimage continuous_snd) using 1
    ext ⟨e, y⟩
    constructor
    · rintro ⟨⟨⟨e', x⟩, hx⟩, hy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨(e', x), hkf x e' ▸ hy, rfl⟩
    · rintro ⟨⟨e', x⟩, hx, hy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      refine ⟨⟨(e', x), rfl⟩, ?_⟩
      show k (e', f x) ∈ range φ.map
      rwa [hkf]
  have hp₀ : ((0, h p₀), OpenCone.apex) ∈ ψ.prodMap (Fin 0 → ℝ) ⁻¹'
      ((range fun z : (Fin 0 → ℝ) × X.carrier => (z.1, f z.2)) ∩ k ⁻¹' range φ.map) := by
    refine ⟨⟨(0, φ.map (p₀, OpenCone.apex)), Prod.ext rfl he.self_of_nhds⟩, ?_⟩
    exact ⟨_, ((congrArg k (congrArg (Prod.mk 0) he.self_of_nhds.symm)).trans (hkf _ _)).symm⟩
  obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 (0, h p₀) hp₀ (congrArg Prod.snd (hval p₀ he.self_of_nhds))
  obtain ⟨D', hD'⟩ := (hA 1).differentiableAt (hU.inter hW) ⟨hp₀, hpW⟩
  refine injective_of_eventually_leftInverse hD (hD'.comp (h p₀)
    ((hasFDerivAt_const (0 : Fin 0 → ℝ) (h p₀)).prodMk (hasFDerivAt_id (h p₀)))) ?_
  filter_upwards [he] with p hp
  exact congrArg Prod.fst (hval p hp)

/-- A conically smooth open embedding is an open map of conically smooth stratified spaces. -/
theorem isOpenStratifiedMorphism (hf : IsConicallySmoothOpenEmbedding f) :
    IsOpenStratifiedMorphism f :=
  ⟨hf.1.1, .of_isEmbedding_isOpenMap hf.1.2.1 hf.2, immersesStrata hf⟩

/-- The open embeddings of conically smooth stratified spaces are the open maps which reflect the
order of the strata and whose inverse is conically smooth: a stratified map into the source is
conically smooth when its composite with the map is. -/
theorem isConicallySmoothOpenEmbedding_iff :
    IsConicallySmoothOpenEmbedding f ↔ IsOpenStratifiedMorphism f ∧
      (∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
        X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') ∧
      ∀ (W : ConicallySmoothStratifiedSpace) (g : W.carrier → X.carrier),
        (∃ G : StratifiedHom W.toStratifiedSpace.strat X.toStratifiedSpace.strat,
          ⇑G.toContinuousMap = g) → IsConicallySmoothMap (f ∘ g) → IsConicallySmoothMap g :=
  ⟨fun h => ⟨isOpenStratifiedMorphism h, h.1.2.2.1, h.1.2.2.2.1⟩, fun ⟨h, hle, hinv⟩ =>
    ⟨⟨h.1, h.2.1.isEmbedding, hle, hinv, isStratifiedSubspace_of_isOpen h.2.1.isOpen_range⟩,
      h.2.1.isOpenMap⟩⟩

end SharedLemmasB
