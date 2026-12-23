/-
The cocycle of a character on a branched piece.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.CharacterExtension
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Finite
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Loops

/-!
# Characters on a branched piece

A character of prime power order of the branched cover which kills what dies in the part over the
filling extends to the completion over the trace: there is a cocycle there, with values in a larger
cyclic group of the same prime, reading the character through the inclusion compatible with the
standard characters along every map homotopic to the given one.

## Main results

* `FarTopology.CG.exists_characterCocycle`.
* `FarTopology.CG.exists_characterCocycle_completion`: in the completion over a trace.
-/

open Set Topology Function AlgebraicTopology SingularSimplex
open TopManifold TopManifold.SolidTorusGluing CassonGordon
open SingularHomology (integralH1)
open Knot.IsZeroSurgeryOfLift (chainClass chainImage)
open scoped Manifold

noncomputable section

namespace FarTopology.CG

variable {Y M V P : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace V]
  [TopologicalSpace P]

/-- **The cocycle of a character.** -/
theorem exists_characterCocycle (Φ : C(M, V)) (J : C(V, P)) (hJ : Injective (integralH1.map J))
    [Module.Finite ℤ (integralH1 P)] {m : ℕ} [NeZero m] (hm : IsPrimePow m)
    (χ : integralH1 M →+ ZMod m) (hχ : ∀ x, integralH1.map Φ x = 0 → χ x = 0) (i : C(Y, M)) :
    ∃ (B : ℕ) (_ : NeZero B) (e : ZMod m →+ ZMod B) (aA : singularCochain P (ZMod B) 1),
      IsPrimePow B ∧
      (∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x) ∧ aA ∈ singularCocyclesB ℤ P (ZMod B) 1 ∧
      ∀ {N : Type} [TopologicalSpace N] (f : C(Y, N)) (iP : C(N, P)),
        (iP.comp f).Homotopic ((J.comp Φ).comp i) →
          ∀ c : singularChain Y 1, singularChainBoundary Y 1 c = 0 →
            Finsupp.linearCombination ℤ aA (chainImage (iP.comp f) c) =
              e (χ (chainClass (chainImage i c))) := by
  obtain ⟨p, a, hp, ha, rfl⟩ := hm
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, hab, aA, haA, hval⟩ := exists_cocycle_extension_of_injective Φ J hJ χ hχ
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨e, he⟩ : ∃ e : ZMod (p ^ a) →+ ZMod (p ^ b),
      ∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x := by
    refine ⟨ZMod.lift (p ^ a)
      ⟨zmultiplesHom (ZMod (p ^ b)) ((p ^ (b - a) : ℕ) : ZMod (p ^ b)), ?_⟩, fun x => ?_⟩
    · rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_add,
        Nat.add_sub_of_le hab, ZMod.natCast_self]
    · obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
      rw [ZMod.lift_coe]
      simp only [zmultiplesHom_apply]
      rw [zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
        ZMod.stdAddChar_coe]
      congr 1
      push_cast
      rw [show (p : ℂ) ^ b = (p : ℂ) ^ (b - a) * (p : ℂ) ^ a by
        rw [← pow_add, Nat.sub_add_cancel hab]]
      field_simp
  refine ⟨p ^ b, inferInstance, e, aA, ⟨p, b, hp, ha.trans_le hab, rfl⟩, he, haA,
    fun {N} _ f iP h c hc => ?_⟩
  have hi : singularChainBoundary M 1 (chainImage i c) = 0 :=
    (singularChainBoundary_singularChainPush 1 i c).trans (by rw [hc, map_zero])
  rw [linearCombination_eq_of_homotopic haA h hc,
    show chainImage ((J.comp Φ).comp i) c = chainImage (J.comp Φ) (chainImage i c) from
      (congrArg (Finsupp.mapDomain · c) (funext fun σ =>
        Knot.CassonGordon.singularSimplexMap_comp 1 (J.comp Φ) i σ)).trans Finsupp.mapDomain_comp,
    hval _ hi]
  refine ZMod.injective_stdAddChar ?_
  rw [he]
  set x := χ (chainClass (chainImage i c))
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Int.cast_natCast, ← Int.cast_natCast x.val, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show (p : ℂ) ^ b = (p : ℂ) ^ (b - a) * (p : ℂ) ^ a by
    rw [← pow_add, Nat.sub_add_cancel hab]]
  field_simp

open Knot.CappedTube (Sphere₃)

/-- **The cocycle of a character on the completion over a trace.** -/
theorem exists_characterCocycle_completion {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L}
    {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {eQ : C(Sphere₃, Q)}
    (hQ : IsTopologicalManifold 4 Q) (heQ : IsEmbedding eQ) (heb : range eQ = boundary 4 Q)
    {D : Set Q} {k : Fin 1 × Circle → Sphere₃} (hD : IsSliceDisc D (eQ '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) {E : Type} [TopologicalSpace E]
    {p : E → ↥(traceSphere T eQ D)ᶜ} (hp : IsCoveringMap p) [CompactSpace (Completion p)]
    (hP : IsTopologicalManifold 4 (Completion p)) (Φ : C(M, V)) (J : C(V, Completion p))
    (hJ : IsEmbedding J)
    (hJr : range J = Completion.proj ⁻¹' range (inlMap (eQ ∘ T.circleTubeMap) handleTorus))
    {m : ℕ} [NeZero m] (hm : IsPrimePow m) (χ : integralH1 M →+ ZMod m)
    (hχ : ∀ x, integralH1.map Φ x = 0 → χ x = 0) (i : C(Y, M)) :
    ∃ (B : ℕ) (_ : NeZero B) (e : ZMod m →+ ZMod B)
        (aA : singularCochain (Completion p) (ZMod B) 1),
      IsPrimePow B ∧
      (∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x) ∧
      aA ∈ singularCocyclesB ℤ (Completion p) (ZMod B) 1 ∧
      ∀ {N : Type} [TopologicalSpace N] (f : C(Y, N)) (iP : C(N, Completion p)),
        (iP.comp f).Homotopic ((J.comp Φ).comp i) →
          ∀ c : singularChain Y 1, singularChainBoundary Y 1 c = 0 →
            Finsupp.linearCombination ℤ aA (chainImage (iP.comp f) c) =
              e (χ (chainClass (chainImage i c))) :=
  have : Module.Finite ℤ (integralH1 (Completion p)) := finite_homology hP 1
  exists_characterCocycle Φ J (injective_map_trace hQ heQ heb hD hk hp J hJ hJr) hm χ hχ i

omit [TopologicalSpace Y] in
/-- A character killing the torsion classes that die kills all of them when homology is finite. -/
theorem apply_eq_zero_of_torsion_ker [Finite (integralH1 M)] {G : Type} [AddCommGroup G]
    (Φ : C(M, V)) (χ : integralH1 M →+ G)
    (hχ : ∀ x ∈ ((integralH1.map Φ).toAddMonoidHom.comp
        (AddCommGroup.torsion (integralH1 M)).subtype).ker,
      χ x.1 = 0) {x : integralH1 M} (hx : integralH1.map Φ x = 0) : χ x = 0 :=
  hχ ⟨x, isOfFinAddOrder_of_finite x⟩ hx

end FarTopology.CG
